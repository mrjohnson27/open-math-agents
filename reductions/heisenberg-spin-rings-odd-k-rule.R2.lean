import OMAStatements.S_heisenberg_spin_rings_odd_k_rule
import Mathlib

/-! Tightened reduction of the odd spin-ring k-rule: formalize and discharge the exact a=2 sector for every odd N>=5 and physical spin. Only a>=3 remains in the two momentum-block hypotheses. Uses the generic decomposition and known a=0,1 cases already developed in our R1, and the exact two-magnon proof. Credit: @mrjohnson27. Not a complete proof of the full k-rule. -/

/-! Verified development module: heisenberg-spin-rings-odd-k-rule.R1 -/
section

/-!
# Fourier-block reduction for the odd Heisenberg spin ring

Bärwinkel, Hage, Schmidt and Schnack, cond-mat/0303386, section IV A (the known one-magnon case).
This file proves the zero- and one-magnon cases against the supplied Hamiltonian, and proves
translation commutation, sector preservation and the complete finite-order momentum decomposition
of each energy eigenspace. The remaining statements concern the minima and simplicity of the
predicted momentum blocks, and strictly separating those from all other blocks.
-/
open Matrix BigOperators
open OMA.S_heisenberg_spin_rings_odd_k_rule

open BigOperators
open ZMod
namespace SpinFourier
variable {N : ℕ} [NeZero N]

/-- Fourier transform of a cyclic translation (a group-indexed sequence). -/
theorem dft_translate (v : ZMod N → ℂ) (t k : ZMod N) :
    ZMod.dft (fun j => v (j - t)) k = stdAddChar (-(t*k)) * ZMod.dft v k := by
  classical
  rw [ZMod.dft_apply, ZMod.dft_apply, Finset.mul_sum]
  simp only [smul_eq_mul]
  rw [← Equiv.sum_comp (Equiv.addRight t)]
  apply Finset.sum_congr rfl
  intro j _
  change stdAddChar (-((j+t)*k)) * v (j+t-t) = _
  simp only [add_sub_cancel_right, add_mul, neg_add, AddChar.map_add_eq_mul]
  ring

private noncomputable def circ (A s : ℂ) (v : ZMod N → ℂ) : ZMod N → ℂ :=
  fun j => A * v j + s * (v (j-1) + v (j+1))

theorem dft_circ (A s : ℂ) (v : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (circ A s v) k =
        (A + s * (stdAddChar (-k) + stdAddChar k)) * ZMod.dft v k := by
  classical
  have he : circ A s v = A • v + s • ((fun j => v (j-(1:ZMod N))) + (fun j => v (j-(-1:ZMod N)))) := by
    funext j; simp [circ]; ring
  rw [he, map_add, _root_.map_smul, _root_.map_smul, map_add]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,dft_translate, one_mul, neg_mul, neg_neg]
  ring

/-- The character and inverse character are the cosine dispersion relation. -/
theorem char_sum (k : ZMod N) :
    stdAddChar (-k) + stdAddChar k = (2 * Real.cos (2*Real.pi*(k.val : ℝ)/(N : ℝ)) : ℝ) := by
  have hk : (k.val : ZMod N) = k := ZMod.natCast_zmod_val k
  have h1 := ZMod.stdAddChar_coe (N:=N) (-(k.val : ℤ))
  have h2 := ZMod.stdAddChar_coe (N:=N) (k.val : ℤ)
  simp only [Int.cast_neg, Int.cast_natCast, hk] at h1 h2
  rw [h1,h2]
  push_cast
  rw [Complex.cos]
  ring_nf

/-- On an odd ring the two nearest Fourier frequencies to π are exactly the minimizers. -/
theorem cos_min_odd {n k : ℕ} (hn : 3 ≤ n) (ho : Odd n) (hk : k < n) :
    Real.cos (2*Real.pi*(n/2 : ℕ)/(n : ℝ)) ≤ Real.cos (2*Real.pi*k/(n : ℝ)) ∧
    (Real.cos (2*Real.pi*(n/2 : ℕ)/(n : ℝ)) = Real.cos (2*Real.pi*k/(n : ℝ)) ↔
      k = n/2 ∨ k = n/2+1) := by
  obtain ⟨b,hb⟩ := ho
  let m := min k (n-k)
  have hm : m ≤ n/2 := by dsimp [m]; omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hπ := Real.pi_pos
  have he : Real.cos (2*Real.pi*k/(n : ℝ)) = Real.cos (2*Real.pi*m/(n : ℝ)) := by
    by_cases h : k ≤ n-k
    · simp [m,min_eq_left h]
    · have h' : n-k ≤ k := by omega
      have hc : (↑(n-k) : ℝ) = (n : ℝ) - (k : ℝ) := by exact_mod_cast (Nat.cast_sub (by omega : k ≤ n) : ((n-k:ℕ):ℝ) = _)
      rw [show m = n-k by exact min_eq_right h',hc]
      rw [show 2*Real.pi*((n:ℝ)-(k:ℝ))/(n:ℝ) = 2*Real.pi - 2*Real.pi*k/(n:ℝ) by field_simp <;> ring, Real.cos_two_pi_sub]
  rw [he]
  have hnon : 0 ≤ 2*Real.pi*(m : ℝ)/(n:ℝ) := by positivity
  have htop : 2*Real.pi*(n/2 : ℕ)/(n:ℝ) ≤ Real.pi := by
    apply (div_le_iff₀ hn').2
    have h2 : (2:ℝ)*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    nlinarith only [mul_le_mul_of_nonneg_left h2 hπ.le]
  have hle : 2*Real.pi*(m : ℝ)/(n:ℝ) ≤ 2*Real.pi*(n/2 : ℕ)/(n:ℝ) := by
    gcongr
  refine ⟨Real.cos_le_cos_of_nonneg_of_le_pi hnon htop hle, ?_⟩
  constructor
  · intro hcos
    have hm' : m = n/2 := by
      by_contra hh
      have hmLt : m < n/2 := lt_of_le_of_ne hm hh
      have hlt : 2*Real.pi*(m : ℝ)/(n:ℝ) < 2*Real.pi*(n/2 : ℕ)/(n:ℝ) := by gcongr
      exact (Real.cos_lt_cos_of_nonneg_of_le_pi hnon htop hlt).ne hcos
    dsimp [m] at hm'
    omega
  · intro h
    have hm' : m = n/2 := by rcases h with h | h <;> dsimp [m] <;> omega
    rw [hm']

/-- Finite sequences supported on a prescribed set of Fourier modes. -/
private noncomputable def supported {ι : Type*} (S : Set ι) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∀ k ∉ S, v k = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb k hk; simp [ha k hk,hb k hk]
  smul_mem' := by intro c v hv k hk; simp [hv k hk]

private noncomputable def supportedEquiv {ι : Type*} (S : Set ι) :
    supported S ≃ₗ[ℂ] (S → ℂ) := by
  classical
  exact {
  toFun v k := v.val k.val
  invFun f := ⟨fun k => if h : k ∈ S then f ⟨k,h⟩ else 0, fun k hk => dif_neg hk⟩
  left_inv v := by
    ext k
    by_cases h : k ∈ S
    · exact dif_pos h
    · change (if h : k ∈ S then v.val k else 0) = v.val k
      exact (dif_neg h).trans (v.property k h).symm
  right_inv f := by funext k; exact dif_pos k.property
  map_add' a b := rfl
  map_smul' c a := rfl }

theorem dim_supported {ι : Type*} (S : Set ι) [Fintype S] :
    Module.finrank ℂ (supported S) = Fintype.card S := by
  rw [(supportedEquiv S).finrank_eq, Module.finrank_pi_fintype]
  simp


end SpinFourier

namespace OMA.R_heisenberg_spin_rings_odd_k_rule_R1

private theorem site_apply {N d : ℕ} (i : Fin N) (M : Matrix (Fin d) (Fin d) ℂ)
    (σ τ : Fin N → Fin d) :
  atSite i M σ τ = if ∀ k, k ≠ i → σ k = τ k then M (σ i) (τ i) else 0 := rfl

theorem site_prod {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (M L : Matrix (Fin d) (Fin d) ℂ) (σ τ : Fin N → Fin d) :
    (atSite i M * atSite j L) σ τ =
    if ∀ k, k ≠ i → k ≠ j → σ k = τ k then M (σ i) (τ i) * L (σ j) (τ j) else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · rw [if_pos h]
    let ρ := Function.update σ i (τ i)
    rw [Finset.sum_eq_single ρ]
    · rw [site_apply, site_apply, if_pos, if_pos]
      · simp [ρ, Function.update_of_ne hij.symm]
      · intro k hkj
        by_cases hki : k = i
        · subst k; simp [ρ]
        · simp [ρ, Function.update_of_ne hki, h k hki hkj]
      · intro k hki
        simp [ρ, Function.update_of_ne hki]
    · intro w _ hw
      rw [site_apply, site_apply]
      split_ifs with h1 h2 <;> try simp
      · exfalso; apply hw
        funext k
        by_cases hk : k = i
        · subst k
          simp [ρ, h2 i hij]
        · simp [ρ, Function.update_of_ne hk, ← h1 k hk]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro w _
    rw [site_apply, site_apply]
    split_ifs with h1 h2 <;> try simp
    · exfalso; exact h (fun k hki hkj => (h1 k hki).trans (h2 k hkj))

private theorem site_sz {N d : ℕ} (i : Fin N) (σ τ : Fin N → Fin d) :
    atSite i (sz d) σ τ = if σ = τ then ((d : ℂ)-1)/2 - (σ i : ℕ) else 0 := by
  classical
  rw [site_apply]
  unfold sz
  by_cases h : σ = τ
  · subst τ; simp
  · rw [if_neg h]
    split_ifs with h₁ <;> try rfl
    simp only [Matrix.diagonal_apply]
    rw [if_neg]
    intro he
    apply h
    funext k
    by_cases hk : k = i
    · subst k; exact he
    · exact h₁ k hk

theorem totalSz_apply {N d : ℕ} (σ τ : Fin N → Fin d) :
    totalSz N d σ τ = if σ = τ then (N : ℂ) * (((d : ℂ)-1)/2) - ∑ i, ((σ i : ℕ) : ℂ) else 0 := by
  classical
  simp only [totalSz, Matrix.sum_apply, site_sz]
  by_cases h : σ = τ
  · simp [h, Finset.sum_sub_distrib]
  · simp [h]

theorem totalSz_mulVec {N d : ℕ} (v : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    (totalSz N d).mulVec v σ =
    ((N : ℂ) * (((d : ℂ)-1)/2) - ∑ i, ((σ i : ℕ) : ℂ)) * v σ := by
  classical
  simp only [Matrix.mulVec, dotProduct, totalSz_apply]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem sector_iff {N d a : ℕ} (v : (Fin N → Fin d) → ℂ) :
    v ∈ sector N d a ↔ ∀ σ, (∑ i, (σ i : ℕ)) ≠ a → v σ = 0 := by
  classical
  rw [sector, Module.End.mem_eigenspace_iff]
  change (totalSz N d).mulVec v = _ • v ↔ _
  constructor
  · intro h σ hσ
    have he := congrFun h σ
    rw [totalSz_mulVec] at he
    simp only [Pi.smul_apply, smul_eq_mul] at he
    have hh : ((a : ℂ) - ∑ i, ((σ i : ℕ) : ℂ)) * v σ = 0 := by linear_combination he
    rcases mul_eq_zero.mp hh with hh | hv
    · exfalso; apply hσ
      exact_mod_cast (sub_eq_zero.mp hh).symm
    · exact hv
  · intro h
    funext σ
    rw [totalSz_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hh : (∑ i, (σ i : ℕ)) = a
    · have hh' : ∑ i, ((σ i : ℕ) : ℂ) = (a : ℂ) := by exact_mod_cast hh
      rw [hh']; ring
    · simp [h σ hh]

theorem exchange_apply {N d : ℕ} (i j : Fin N) (hij : i ≠ j) (σ τ : Fin N → Fin d) :
    exchange d i j σ τ =
    (if σ = τ then (((d : ℂ)-1)/2 - (σ i : ℕ)) * (((d : ℂ)-1)/2 - (σ j : ℕ)) else 0) +
    (if ∀ k, k ≠ i → k ≠ j → σ k = τ k then
      (2 : ℂ)⁻¹ * (sp d (σ i) (τ i) * sm d (σ j) (τ j) +
                     sm d (σ i) (τ i) * sp d (σ j) (τ j)) else 0) := by
  classical
  simp only [exchange, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, site_prod i j hij]
  by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · simp only [if_pos h]
    congr 1
    unfold sz
    simp only [Matrix.diagonal_apply]
    by_cases hσ : σ = τ
    · subst τ; simp
    · rw [if_neg hσ]
      by_cases hi : σ i = τ i
      · have hj : σ j ≠ τ j := by
          intro he; apply hσ; funext k
          by_cases hik : k = i
          · subst k; exact hi
          by_cases hjk : k = j
          · subst k; exact he
          exact h k hik hjk
        simp [hi, hj]
      · simp [hi]
  · have hσ : σ ≠ τ := fun he => h (by subst τ; simp)
    simp [h, hσ]

private theorem sp_zero_col {d : ℕ} (a b : Fin d) (hb : (b : ℕ) = 0) :
    sp d a b = 0 := by
  simp [sp, hb]

private theorem sp_one_col {d : ℕ} (a b : Fin d) (hb : (b : ℕ) = 1) :
    sp d a b = if (a : ℕ) = 0 then (Real.sqrt ((d : ℝ)-1) : ℂ) else 0 := by
  have he : (1 = (a : ℕ) + 1) ↔ (a : ℕ) = 0 := by omega
  simp [sp, hb, he]

private theorem sm_zero_col {d : ℕ} (a b : Fin d) (hb : (b : ℕ) = 0) :
    sm d a b = if (a : ℕ) = 1 then (Real.sqrt ((d : ℝ)-1) : ℂ) else 0 := by
  unfold sm sp
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hb, zero_add]
  split_ifs with h <;> simp [h]

theorem exchange_vacuum {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (σ τ : Fin N → Fin d) (hτ : ∀ k, (τ k : ℕ) = 0) :
    exchange d i j σ τ = if σ = τ then (((d : ℂ)-1)/2)^2 else 0 := by
  rw [exchange_apply i j hij]
  simp only [sp_zero_col _ _ (hτ i), sp_zero_col _ _ (hτ j), zero_mul, mul_zero, add_zero]
  by_cases h : σ = τ
  · subst σ; simp [hτ, pow_two]
  · simp [h]

private theorem ring_nofix {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : i ≠ finRotate N i := by
  haveI : NeZero N := ⟨by omega⟩
  rw [finRotate_apply]
  intro he
  have hh := congrArg Fin.val he
  simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < N by omega)] at hh
  have hi := i.isLt
  by_cases h : i.val + 1 < N
  · rw [Nat.mod_eq_of_lt h] at hh; omega
  · have hs : i.val + 1 = N := by omega
    rw [hs, Nat.mod_self] at hh; omega

theorem hamiltonian_vacuum_col {N d : ℕ} (hN : 2 ≤ N) (σ τ : Fin N → Fin d)
    (hτ : ∀ k, (τ k : ℕ) = 0) :
    hamiltonian N d σ τ = if σ = τ then (N : ℂ) * (((d : ℂ)-1)/2)^2 else 0 := by
  classical
  simp only [hamiltonian, Matrix.sum_apply, exchange_vacuum _ _ (ring_nofix hN _) _ _ hτ]
  by_cases h : σ = τ <;> simp [h]

private def vacuum {N d : ℕ} (hd : 2 ≤ d) : Fin N → Fin d := fun _ => ⟨0, by omega⟩

private theorem vacuum_sum_eq {N d : ℕ} (hd : 2 ≤ d) (σ : Fin N → Fin d) :
    (∑ i, (σ i : ℕ)) = 0 ↔ σ = vacuum hd := by
  constructor
  · intro h; funext i; apply Fin.ext
    have hh : (σ i : ℕ) ≤ ∑ j, (σ j : ℕ) := Finset.single_le_sum (f := fun j : Fin N => (σ j).val) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    change (σ i : ℕ) = 0
    omega
  · intro h; subst σ; simp [vacuum]

private noncomputable def vacuumVector {N d : ℕ} (hd : 2 ≤ d) : (Fin N → Fin d) → ℂ :=
  fun σ => if σ = vacuum hd then 1 else 0

private theorem vacuumVector_ne {N d : ℕ} (hd : 2 ≤ d) :
    (vacuumVector hd : (Fin N → Fin d) → ℂ) ≠ 0 := by
  intro h
  have hh := congrFun h (vacuum hd)
  simp [vacuumVector] at hh

theorem vacuum_sector_span {N d : ℕ} (hd : 2 ≤ d) :
    sector N d 0 = ℂ ∙ (vacuumVector hd) := by
  ext v
  rw [sector_iff, Submodule.mem_span_singleton]
  constructor
  · intro h
    use v (vacuum hd)
    funext σ
    by_cases he : σ = vacuum hd
    · subst σ; simp [vacuumVector]
    · have hs : (∑ i, (σ i : ℕ)) ≠ 0 := fun h0 => he ((vacuum_sum_eq hd σ).mp h0)
      simp [vacuumVector, he, h σ hs]
  · rintro ⟨c, rfl⟩ σ hσ
    have hne : σ ≠ vacuum hd := fun he => hσ ((vacuum_sum_eq hd σ).mpr he)
    simp [vacuumVector, hne]

private theorem vacuumH {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) :
    (hamiltonian N d).mulVec (vacuumVector hd) =
       ((N : ℂ) * (((d : ℂ)-1)/2)^2) • (vacuumVector hd) := by
  classical
  funext σ
  simp only [Matrix.mulVec, dotProduct, vacuumVector, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (vacuum hd)]
  · rw [if_pos rfl, mul_one, hamiltonian_vacuum_col hN _ _ (fun _ => rfl)]
    split_ifs <;> simp
  · intro b _ hb; simp [hb]
  · simp

private theorem vacuumT {N d : ℕ} (hd : 2 ≤ d) :
    (shift N d).mulVec (vacuumVector hd) = vacuumVector hd := by
  classical
  funext σ
  simp only [Matrix.mulVec, dotProduct, vacuumVector, shift, Matrix.of_apply]
  rw [Finset.sum_eq_single (vacuum hd)]
  · have he : (vacuum hd : Fin N → Fin d) ∘ (finRotate N).symm = vacuum hd := rfl
    rw [he]
    simp
  · intro b _ hb; simp [hb]
  · simp

theorem vacuum_case {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) :
    ∃ E : ℝ, IsLeast (sectorLevels N d 0) E ∧
      Module.finrank ℂ (lowestSpace N d 0 E) = 1 ∧
      ∀ v ∈ lowestSpace N d 0 E, (shift N d).mulVec v = v := by
  let E : ℝ := (N : ℝ) * (((d : ℝ)-1)/2)^2
  have hEv : (hamiltonian N d).mulVec (vacuumVector hd) = (E : ℂ) • vacuumVector hd := by
    simpa [E] using vacuumH hN hd
  have hmem : vacuumVector hd ∈ sector N d 0 := by
    rw [vacuum_sector_span hd]
    exact Submodule.mem_span_singleton_self _
  have hspan := vacuum_sector_span (N := N) hd
  have allH : ∀ v ∈ sector N d 0, (hamiltonian N d).mulVec v = (E : ℂ) • v := by
    intro v hv
    rw [hspan, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [Matrix.mulVec_smul, hEv, smul_comm]
  have heq : lowestSpace N d 0 E = sector N d 0 := by
    ext v
    change (v ∈ sector N d 0 ∧ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E : ℂ)) ↔ _
    rw [Module.End.mem_eigenspace_iff]
    change (v ∈ sector N d 0 ∧ (hamiltonian N d).mulVec v = (E : ℂ) • v) ↔ _
    exact ⟨And.left, fun hv => ⟨hv, allH v hv⟩⟩
  refine ⟨E, ⟨⟨vacuumVector hd, hmem, vacuumVector_ne hd, hEv⟩, ?_⟩, ?_, ?_⟩
  · rintro e ⟨v,hv,hne,hev⟩
    have he := (allH v hv).symm.trans hev
    have hc := smul_left_injective ℂ hne he
    exact le_of_eq (by exact_mod_cast hc)
  · rw [heq,hspan,finrank_span_singleton (vacuumVector_ne hd)]
  · intro v hv
    rw [heq,hspan,Submodule.mem_span_singleton] at hv
    obtain ⟨c,rfl⟩ := hv
    rw [Matrix.mulVec_smul, vacuumT hd]


private def magnon {N d : ℕ} (hd : 2 ≤ d) (i : Fin N) : Fin N → Fin d :=
  fun k => if k = i then ⟨1, by omega⟩ else ⟨0, by omega⟩

private theorem magnon_val {N d : ℕ} (hd : 2 ≤ d) (i k : Fin N) :
    (magnon hd i k : ℕ) = if k = i then 1 else 0 := by
  unfold magnon
  split_ifs <;> rfl

private theorem magnon_injective {N d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (magnon (N := N) hd) := by
  intro i j h
  have hh := congrArg (fun f : Fin N → Fin d => (f i : ℕ)) h
  simp [magnon_val] at hh
  by_contra he
  simp [he] at hh

private theorem magnon_sum_eq {N d : ℕ} (hd : 2 ≤ d) (σ : Fin N → Fin d) :
    (∑ i, (σ i : ℕ)) = 1 ↔ ∃ j, σ = magnon hd j := by
  classical
  constructor
  · intro h
    have hex : ∃ j, (σ j : ℕ) ≠ 0 := by
      by_contra! hh
      simp [hh] at h
    obtain ⟨j,hj⟩ := hex
    have hjle : (σ j : ℕ) ≤ ∑ i, (σ i : ℕ) := Finset.single_le_sum (f := fun i : Fin N => (σ i).val) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    have hj1 : (σ j : ℕ) = 1 := by omega
    have hs : (∑ i ∈ Finset.univ.erase j, (σ i : ℕ)) = 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at h
      omega
    refine ⟨j, ?_⟩
    funext i; apply Fin.ext
    rw [magnon_val]
    by_cases hi : i = j
    · subst i; simp [hj1]
    · rw [if_neg hi]
      have hh : (σ i : ℕ) ≤ ∑ i ∈ Finset.univ.erase j, (σ i : ℕ) :=
        Finset.single_le_sum (f := fun k : Fin N => (σ k).val) (fun k _ => Nat.zero_le _) (by simp [hi])
      omega
  · rintro ⟨j,rfl⟩
    simp [magnon_val]

private theorem magnon_val_eq {N d : ℕ} (hd : 2 ≤ d) (i k : Fin N) :
    ((magnon hd i k : ℕ) : ℂ) = if k = i then 1 else 0 := by
  rw [magnon_val]; split_ifs <;> simp

private noncomputable def insertMagnon {N d : ℕ} (hd : 2 ≤ d) (v : Fin N → ℂ) :
    (Fin N → Fin d) → ℂ := fun σ => ∑ i, if σ = magnon hd i then v i else 0

private theorem insertMagnon_at {N d : ℕ} (hd : 2 ≤ d) (v : Fin N → ℂ) (i : Fin N) :
    insertMagnon hd v (magnon hd i) = v i := by
  unfold insertMagnon
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [show magnon hd i ≠ magnon hd b from (magnon_injective hd).ne (Ne.symm hb)]
  · simp

private theorem insertMagnon_zero {N d : ℕ} (hd : 2 ≤ d) (v : Fin N → ℂ)
    (σ : Fin N → Fin d) (hσ : ¬∃ j, σ = magnon hd j) :
    insertMagnon hd v σ = 0 := by
  unfold insertMagnon
  apply Finset.sum_eq_zero
  intro i _; exact if_neg (fun h => hσ ⟨i,h⟩)

private theorem insertMagnon_mem {N d : ℕ} (hd : 2 ≤ d) (v : Fin N → ℂ) :
    insertMagnon hd v ∈ sector N d 1 := by
  rw [sector_iff]; intro σ hσ; apply insertMagnon_zero
  simpa only [← magnon_sum_eq hd] using hσ

private theorem insertMagnon_surj {N d : ℕ} (hd : 2 ≤ d) (v : (Fin N → Fin d) → ℂ)
    (hv : v ∈ sector N d 1) :
    insertMagnon hd (fun i => v (magnon hd i)) = v := by
  funext σ
  by_cases hσ : ∃ j, σ = magnon hd j
  · obtain ⟨j,rfl⟩ := hσ; simp [insertMagnon_at]
  · rw [insertMagnon_zero hd _ _ hσ]
    exact ((sector_iff v).mp hv σ (fun h => hσ ((magnon_sum_eq hd σ).mp h))).symm

private theorem magnon_shift {N d : ℕ} (hd : 2 ≤ d) (i : Fin N) :
    magnon hd i ∘ (finRotate N).symm = magnon hd (finRotate N i) := by
  funext k; apply Fin.ext
  simp only [Function.comp_apply,magnon_val,Equiv.symm_apply_eq]

private theorem insertMagnon_shift {N d : ℕ} (hd : 2 ≤ d) (v : Fin N → ℂ) :
    (shift N d).mulVec (insertMagnon hd v) = insertMagnon hd (v ∘ (finRotate N).symm) := by
  classical
  funext σ
  simp only [Matrix.mulVec, dotProduct, shift, Matrix.of_apply]
  let τ := σ ∘ finRotate N
  have he : σ = τ ∘ (finRotate N).symm := by
    funext k; simp only [τ,Function.comp_apply,Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single τ]
  · rw [if_pos he, one_mul]
    by_cases hσ : ∃ j, σ = magnon hd j
    · obtain ⟨j,rfl⟩ := hσ
      have hτ : τ = magnon hd ((finRotate N).symm j) := by
        funext k; apply Fin.ext; simp only [τ,Function.comp_apply,magnon_val,Equiv.eq_symm_apply]
      rw [hτ,insertMagnon_at,insertMagnon_at]; rfl
    · rw [insertMagnon_zero hd _ _ hσ, insertMagnon_zero hd _ _]
      intro ⟨j,hj⟩
      exact hσ ⟨finRotate N j, by rw [he,hj,magnon_shift]⟩
  · intro b _ hb; rw [if_neg]
    · simp
    · intro h; apply hb
      funext k
      change b k = σ (finRotate N k)
      rw [h]
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
  · simp


private theorem magnon_exchange {N d : ℕ} (hd : 2 ≤ d)
    (i j : Fin N) (hij : i ≠ j) (σ : Fin N → Fin d) (k : Fin N) :
    exchange d i j σ (magnon hd k) =
    (if σ = magnon hd k then
      (((d : ℂ)-1)/2 - (if i=k then 1 else 0)) *
      (((d : ℂ)-1)/2 - (if j=k then 1 else 0)) else 0) +
    (if i=k ∧ σ = magnon hd j then ((d : ℂ)-1)/2 else 0) +
    (if j=k ∧ σ = magnon hd i then ((d : ℂ)-1)/2 else 0) := by
  classical
  rw [exchange_apply i j hij]
  have diag : (if σ = magnon hd k then
      (((d : ℂ)-1)/2 - (σ i : ℕ)) * (((d : ℂ)-1)/2 - (σ j : ℕ)) else 0) =
    (if σ = magnon hd k then
      (((d : ℂ)-1)/2 - (if i=k then 1 else 0)) *
      (((d : ℂ)-1)/2 - (if j=k then 1 else 0)) else 0) := by
    by_cases h : σ = magnon hd k
    · subst σ; simp only [if_pos rfl, magnon_val_eq]
    · simp only [if_neg h]
  rw [diag, add_assoc]
  congr 1
  have hsq : (Real.sqrt ((d : ℝ)-1) : ℂ) * (Real.sqrt ((d : ℝ)-1) : ℂ) = (d : ℂ)-1 := by
    have h : 0 ≤ (d : ℝ)-1 := by
      have hx : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      linarith
    exact_mod_cast (Real.mul_self_sqrt h)
  by_cases hi : i = k
  · subst k
    have hj : j ≠ i := Ne.symm hij
    rw [sp_one_col (σ i) (magnon hd i i) (by simp [magnon_val]),
      sm_zero_col (σ j) (magnon hd i j) (by simp [magnon_val,hj]),
      sp_zero_col (σ j) (magnon hd i j) (by simp [magnon_val,hj])]
    have he : (∀ l, l ≠ i → l ≠ j → σ l = magnon hd i l) ∧
      (σ i : ℕ) = 0 ∧ (σ j : ℕ) = 1 ↔ σ = magnon hd j := by
      constructor
      · rintro ⟨h,h1,h2⟩
        funext l; apply Fin.ext
        rw [magnon_val]
        by_cases hli : l=i
        · subst l; simp [hij,h1]
        by_cases hlj : l=j
        · subst l; simp [h2]
        rw [h l hli hlj,magnon_val,if_neg hli,if_neg hlj]
      · intro h; subst σ
        simp [magnon_val,hij]
        intro l hli hlj; apply Fin.ext; simp [magnon_val,hli,hlj]
    simp only [mul_zero,add_zero, true_and, hj, false_and, if_false, add_zero]
    by_cases hh : σ = magnon hd j
    · obtain ⟨h0,h1,h2⟩ := he.mpr hh
      rw [if_pos h0, if_pos h1, if_pos h2, if_pos hh, hsq]; ring
    · rw [if_neg hh]
      by_cases h0 : ∀ l, l ≠ i → l ≠ j → σ l = magnon hd i l
      · rw [if_pos h0]
        by_cases h1 : (σ i : ℕ) = 0
        · have h2 : (σ j : ℕ) ≠ 1 := fun h2 => hh (he.mp ⟨h0,h1,h2⟩)
          simp [h1,h2]
        · simp [h1]
      · rw [if_neg h0]
  · by_cases hj : j=k
    · subst k
      rw [sm_zero_col (σ i) (magnon hd j i) (by simp [magnon_val,hi]),
        sp_one_col (σ j) (magnon hd j j) (by simp [magnon_val]),
        sp_zero_col (σ i) (magnon hd j i) (by simp [magnon_val,hi])]
      have he : (∀ l, l ≠ i → l ≠ j → σ l = magnon hd j l) ∧
        (σ i : ℕ) = 1 ∧ (σ j : ℕ) = 0 ↔ σ = magnon hd i := by
        constructor
        · rintro ⟨h,h1,h2⟩
          funext l; apply Fin.ext
          rw [magnon_val]
          by_cases hli : l=i
          · subst l; simp [h1]
          by_cases hlj : l=j
          · subst l; simp [Ne.symm hij,h2]
          rw [h l hli hlj,magnon_val,if_neg hli,if_neg hlj]
        · intro h; subst σ
          simp [magnon_val,Ne.symm hij]
          intro l hli hlj; apply Fin.ext; simp [magnon_val,hli,hlj]
      simp only [zero_mul,zero_add, hi, false_and, if_false, true_and]
      by_cases hh : σ = magnon hd i
      · obtain ⟨h0,h1,h2⟩ := he.mpr hh
        rw [if_pos h0, if_pos h1, if_pos h2, if_pos hh, hsq]; ring
      · rw [if_neg hh]
        by_cases h0 : ∀ l, l ≠ i → l ≠ j → σ l = magnon hd j l
        · rw [if_pos h0]
          by_cases h1 : (σ i : ℕ) = 1
          · have h2 : (σ j : ℕ) ≠ 0 := fun h2 => hh (he.mp ⟨h0,h1,h2⟩)
            simp [h1,h2]
          · simp [h1]
        · rw [if_neg h0]
    · rw [sp_zero_col (σ i) (magnon hd k i) (by simp [magnon_val,hi]),
          sp_zero_col (σ j) (magnon hd k j) (by simp [magnon_val,hj])]
      simp [hi,hj]

private theorem hamiltonian_magnon_col {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    (σ : Fin N → Fin d) (k : Fin N) :
    hamiltonian N d σ (magnon hd k) =
      (if σ = magnon hd k then (N : ℂ)*(((d : ℂ)-1)/2)^2 - ((d : ℂ)-1) else 0) +
      (if σ = magnon hd (finRotate N k) then ((d : ℂ)-1)/2 else 0) +
      (if σ = magnon hd ((finRotate N).symm k) then ((d : ℂ)-1)/2 else 0) := by
  classical
  simp only [hamiltonian,Matrix.sum_apply,magnon_exchange hd _ _ (ring_nofix hN _) _ _,Finset.sum_add_distrib]
  congr 1
  · congr 1
    · by_cases hσ : σ = magnon hd k
      · simp only [if_pos hσ]
        let s : ℂ := ((d : ℂ)-1)/2
        change ∑ i : Fin N, (s - (if i=k then 1 else 0)) * (s - (if finRotate N i=k then 1 else 0)) = _
        have hsplit (i : Fin N) :
            (s - (if i=k then 1 else 0)) * (s - (if finRotate N i=k then 1 else 0)) =
            s^2 - (if i=k then s else 0) - (if finRotate N i=k then s else 0) := by
          have hn := ring_nofix hN i
          split_ifs with h1 h2 <;> try ring
          exfalso; exact hn (h1.trans h2.symm)
        simp_rw [hsplit, Finset.sum_sub_distrib]
        have hsum : (∑ i : Fin N, if finRotate N i = k then s else 0) = s := by
          simpa using (Equiv.sum_comp (finRotate N) (fun i : Fin N => if i=k then s else 0))
        rw [hsum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        dsimp [s]; ring
      · simp [hσ]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [hb]
      · simp
  · rw [Finset.sum_eq_single ((finRotate N).symm k)]
    · simp only [Equiv.apply_symm_apply, true_and]
    · intro b _ hb; rw [if_neg]
      intro hh; exact hb ((finRotate N).eq_symm_apply.mpr hh.1)
    · simp


private theorem insertMagnon_H {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) (v : Fin N → ℂ) :
    (hamiltonian N d).mulVec (insertMagnon hd v) =
    insertMagnon hd (fun j => ((N : ℂ)*(((d : ℂ)-1)/2)^2 - ((d : ℂ)-1))*v j +
      (((d : ℂ)-1)/2) * (v ((finRotate N).symm j) + v (finRotate N j))) := by
  classical
  funext σ
  simp only [Matrix.mulVec, dotProduct, insertMagnon, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum (k : Fin N) : ∑ τ : Fin N → Fin d,
    hamiltonian N d σ τ * (if τ = magnon hd k then v k else 0) =
      hamiltonian N d σ (magnon hd k) * v k := by
    rw [Finset.sum_eq_single (magnon hd k)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  simp_rw [hsum, hamiltonian_magnon_col hN hd, add_mul, Finset.sum_add_distrib]
  conv_lhs =>
    enter [1,2]
    rw [← Equiv.sum_comp (finRotate N).symm]
  conv_lhs =>
    enter [2]
    rw [← Equiv.sum_comp (finRotate N)]
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

private noncomputable def magnonEquiv {N d : ℕ} (hd : 2 ≤ d) :
    (Fin N → ℂ) ≃ₗ[ℂ] sector N d 1 where
  toFun v := ⟨insertMagnon hd v,insertMagnon_mem hd v⟩
  invFun w i := w.val (magnon hd i)
  left_inv v := funext (insertMagnon_at hd v)
  right_inv w := Subtype.ext (insertMagnon_surj hd w.val w.property)
  map_add' v w := by
    apply Subtype.ext; funext σ
    change insertMagnon hd (v+w) σ = insertMagnon hd v σ + insertMagnon hd w σ
    simp only [insertMagnon, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _; split_ifs <;> simp
  map_smul' c v := by
    apply Subtype.ext; funext σ
    change insertMagnon hd (c • v) σ = c * insertMagnon hd v σ
    simp only [insertMagnon, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _; split_ifs <;> simp


private noncomputable def magnonFourier {N d : ℕ} [NeZero N] (hd : 2 ≤ d) :
    (ZMod N → ℂ) ≃ₗ[ℂ] sector N d 1 :=
  (ZMod.dft (N:=N) (E:=ℂ)).symm ≪≫ₗ
    (LinearEquiv.funCongrLeft ℂ ℂ (ZMod.finEquiv N).toEquiv) ≪≫ₗ magnonEquiv hd

private theorem finEquiv_rotate {N : ℕ} [NeZero N] (i : Fin N) :
    ZMod.finEquiv N (finRotate N i) = ZMod.finEquiv N i + 1 := by
  rw [finRotate_apply, map_add, map_one]

private theorem finEquiv_rotate_symm {N : ℕ} [NeZero N] (i : Fin N) :
    ZMod.finEquiv N ((finRotate N).symm i) = ZMod.finEquiv N i - 1 := by
  rw [finRotate_symm_apply, map_sub, map_one]

private theorem magnonFourier_apply {N d : ℕ} [NeZero N] (hd : 2 ≤ d) (f : ZMod N → ℂ) :
    (magnonFourier hd f).val = insertMagnon hd (fun i => (ZMod.dft (N:=N) (E:=ℂ)).symm f (ZMod.finEquiv N i)) := rfl

private noncomputable def dispersion (N d : ℕ) [NeZero N] (k : ZMod N) : ℝ :=
  (N : ℝ)*(((d : ℝ)-1)/2)^2 - ((d : ℝ)-1) +
    ((d : ℝ)-1) * Real.cos (2*Real.pi*(k.val : ℝ)/(N : ℝ))

private theorem fourierDiag_H {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 2 ≤ d)
    (f : ZMod N → ℂ) :
    (hamiltonian N d).mulVec (magnonFourier hd f).val =
      (magnonFourier hd (fun k => (dispersion N d k : ℂ) * f k)).val := by
  let v := (ZMod.dft (N:=N) (E:=ℂ)).symm f
  let A : ℂ := (N : ℂ)*(((d : ℂ)-1)/2)^2 - ((d : ℂ)-1)
  let s : ℂ := ((d : ℂ)-1)/2
  rw [magnonFourier_apply,insertMagnon_H hN hd,magnonFourier_apply]
  have hcir : (ZMod.dft (N:=N) (E:=ℂ)).symm (fun k => (dispersion N d k : ℂ) * f k) =
      SpinFourier.circ A s v := by
    apply (ZMod.dft (N:=N) (E:=ℂ)).injective
    rw [LinearEquiv.apply_symm_apply]
    funext k; rw [SpinFourier.dft_circ,SpinFourier.char_sum]
    have he : ZMod.dft v = f := LinearEquiv.apply_symm_apply _ _
    rw [he]
    simp only [dispersion, A, s, Complex.ofReal_add, Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.ofReal_one]
    ring
  rw [hcir]
  congr 1; funext j
  rw [finEquiv_rotate,finEquiv_rotate_symm]
  rfl

private theorem fourierDiag_T {N d : ℕ} [NeZero N] (hd : 2 ≤ d) (f : ZMod N → ℂ) :
    (shift N d).mulVec (magnonFourier hd f).val =
      (magnonFourier hd (fun k => ZMod.stdAddChar (-k)*f k)).val := by
  let v := (ZMod.dft (N:=N) (E:=ℂ)).symm f
  rw [magnonFourier_apply,insertMagnon_shift,magnonFourier_apply]
  have htr : (ZMod.dft (N:=N) (E:=ℂ)).symm (fun k => ZMod.stdAddChar (-k)*f k) =
      fun j => v (j-1) := by
    apply (ZMod.dft (N:=N) (E:=ℂ)).injective
    rw [LinearEquiv.apply_symm_apply]
    funext k; rw [SpinFourier.dft_translate]
    simp [v]
  rw [htr]
  congr 1; funext j
  simp only [Function.comp_apply,finEquiv_rotate_symm]
  rfl


private theorem magnonH_iff {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 2 ≤ d)
    (f : ZMod N → ℂ) (E : ℝ) :
    (hamiltonian N d).mulVec (magnonFourier hd f).val = (E : ℂ) • (magnonFourier hd f).val ↔
      ∀ k, dispersion N d k ≠ E → f k = 0 := by
  rw [fourierDiag_H hN hd]
  have he : (E : ℂ) • (magnonFourier hd f).val = (magnonFourier hd ((E : ℂ) • f)).val := by
    rw [_root_.map_smul]; rfl
  rw [he,Subtype.coe_inj,(magnonFourier hd).injective.eq_iff]
  constructor
  · intro h k hk
    have hh := congrFun h k
    change (dispersion N d k : ℂ) * f k = (E : ℂ) * f k at hh
    have hz : ((dispersion N d k : ℂ) - (E : ℂ)) * f k = 0 := by linear_combination hh
    exact (mul_eq_zero.mp hz).resolve_left (by simpa [sub_eq_zero] using hk)
  · intro h; funext k
    change (dispersion N d k : ℂ) * f k = (E : ℂ) * f k
    by_cases hk : dispersion N d k = E
    · simp [hk]
    · simp [h k hk]

private theorem magnonT_iff {N d : ℕ} [NeZero N] (hd : 2 ≤ d)
    (f : ZMod N → ℂ) (q : ℤ) :
    (shift N d).mulVec (magnonFourier hd f).val =
      Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ)) • (magnonFourier hd f).val ↔
      ∀ k, -k ≠ (q : ZMod N) → f k = 0 := by
  rw [fourierDiag_T hd]
  rw [← ZMod.stdAddChar_coe]
  have he : ZMod.stdAddChar (q : ZMod N) • (magnonFourier hd f).val =
      (magnonFourier hd (ZMod.stdAddChar (q : ZMod N) • f)).val := by rw [_root_.map_smul]; rfl
  rw [he,Subtype.coe_inj,(magnonFourier hd).injective.eq_iff]
  have hinj : Function.Injective (ZMod.stdAddChar (N:=N)) := by
    intro a b h; apply ZMod.injective_toCircle
    exact Subtype.ext h
  constructor
  · intro h k hk
    have hh := congrFun h k
    change ZMod.stdAddChar (-k) * f k = ZMod.stdAddChar (q : ZMod N) * f k at hh
    have hz : (ZMod.stdAddChar (-k) - ZMod.stdAddChar (q : ZMod N)) * f k = 0 := by linear_combination hh
    exact (mul_eq_zero.mp hz).resolve_left (fun h0 => hk (hinj (sub_eq_zero.mp h0)))
  · intro h; funext k
    change ZMod.stdAddChar (-k) * f k = ZMod.stdAddChar (q : ZMod N) * f k
    by_cases hk : -k = (q : ZMod N)
    · rw [hk]
    · simp [h k hk]

private theorem least_dispersion {N d : ℕ} [NeZero N] (hN : 3 ≤ N) (hd : 2 ≤ d) (ho : Odd N)
    (k : ZMod N) : dispersion N d (↑(N/2) : ZMod N) ≤ dispersion N d k ∧
      (dispersion N d (↑(N/2) : ZMod N) = dispersion N d k ↔
       k = ↑(N/2) ∨ k = ↑(N/2+1)) := by
  have h1 : N/2 < N := by omega
  have h2 : N/2+1 < N := by omega
  have hlim := SpinFourier.cos_min_odd hN ho (ZMod.val_lt k)
  have hv1 : (↑(N/2) : ZMod N).val = N/2 := ZMod.val_natCast_of_lt h1
  have hv2 : (↑(N/2+1) : ZMod N).val = N/2+1 := ZMod.val_natCast_of_lt h2
  have hpos : 0 < (d:ℝ)-1 := by
    have h' : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold dispersion
  rw [hv1]
  refine ⟨?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hlim.1 hpos.le]
  · constructor
    · intro h
      have hh : Real.cos (2 * Real.pi * (N/2:ℕ) / (N:ℝ)) =
          Real.cos (2 * Real.pi * k.val / (N:ℝ)) := by
        have hh := (mul_left_cancel₀ hpos.ne' (show ((d:ℝ)-1) * Real.cos (2*Real.pi*(N/2:ℕ)/(N:ℝ)) =
          ((d:ℝ)-1)*Real.cos (2*Real.pi*k.val/(N:ℝ)) by linarith only [h]))
        exact hh
      rcases hlim.2.mp hh with hh | hh
      · left; exact (ZMod.val_injective N (hh.trans hv1.symm))
      · right; exact (ZMod.val_injective N (hh.trans hv2.symm))
    · intro h
      rcases h with h | h
      · subst k; rw [hv1]
      · subst k
        have hc := hlim.2.mpr (Or.inr hv2)
        rw [hv2] at hc
        rw [hv2, hc]


private noncomputable def modeEquiv {N d : ℕ} [NeZero N] (hd : 2 ≤ d)
    (U : Submodule ℂ ((Fin N → Fin d) → ℂ)) (hu : U ≤ sector N d 1)
    (S : Set (ZMod N))
    (hiff : ∀ f, (magnonFourier hd f).val ∈ U ↔ ∀ k ∉ S, f k = 0) :
    SpinFourier.supported S ≃ₗ[ℂ] U where
  toFun f := ⟨(magnonFourier hd f.val).val,(hiff _).2 f.property⟩
  invFun v := ⟨(magnonFourier hd).symm ⟨v.val,hu v.property⟩, (hiff _).1 (by
     rw [LinearEquiv.apply_symm_apply]; exact v.property)⟩
  left_inv f := by
    apply Subtype.ext
    exact LinearEquiv.symm_apply_apply _ _
  right_inv v := by
    apply Subtype.ext
    change ((magnonFourier hd) ((magnonFourier hd).symm ⟨v.val,hu v.property⟩)).val = v.val
    rw [LinearEquiv.apply_symm_apply]
  map_add' a b := by
    apply Subtype.ext
    change (magnonFourier hd (a.val+b.val)).val = (magnonFourier hd a.val).val+(magnonFourier hd b.val).val
    rw [map_add]; rfl
  map_smul' c a := by
    apply Subtype.ext
    change (magnonFourier hd (c • a.val)).val = c • (magnonFourier hd a.val).val
    rw [_root_.map_smul]; rfl

theorem magnon_case {N d : ℕ} (hN : 5 ≤ N) (ho : Odd N) (hd : 2 ≤ d) :
    ∃ E : ℝ, IsLeast (sectorLevels N d 1) E ∧
      Module.finrank ℂ (lowestSpace N d 1 E) = 2 ∧
      Module.finrank ℂ (↥(lowestSpace N d 1 E ⊓ shiftSpace N d ((N+1)/2 : ℕ))) = 1 ∧
      Module.finrank ℂ (↥(lowestSpace N d 1 E ⊓ shiftSpace N d (-((N+1)/2 : ℕ) : ℤ))) = 1 := by
  classical
  haveI : NeZero N := ⟨by omega⟩
  let p : ZMod N := (N/2 : ℕ)
  let q : ZMod N := (N/2+1 : ℕ)
  let S : Set (ZMod N) := {p,q}
  let E : ℝ := dispersion N d p
  have hmin (k : ZMod N) : E ≤ dispersion N d k := (least_dispersion (by omega) hd ho k).1
  have hset (k : ZMod N) : dispersion N d k = E ↔ k ∈ S := by
    rw [eq_comm]; simpa [E,S,p,q] using (least_dispersion (by omega) hd ho k).2
  have heq (f : ZMod N → ℂ) : (magnonFourier hd f).val ∈ lowestSpace N d 1 E ↔
      ∀ k ∉ S, f k = 0 := by
    change (magnonFourier hd f).val ∈ sector N d 1 ∧
      (magnonFourier hd f).val ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E : ℂ) ↔ _
    rw [and_iff_right (magnonFourier hd f).property, Module.End.mem_eigenspace_iff]
    change (hamiltonian N d).mulVec (magnonFourier hd f).val = (E : ℂ) • (magnonFourier hd f).val ↔ _
    rw [magnonH_iff (by omega) hd]
    simp only [ne_eq,hset]
  have hleast : IsLeast (sectorLevels N d 1) E := by
    let f : ZMod N → ℂ := fun k => if k=p then 1 else 0
    have hf : f ≠ 0 := by
      intro h; have hh := congrFun h p; simp [f] at hh
    have hmem : (magnonFourier hd f).val ∈ lowestSpace N d 1 E := (heq f).2 (by
      intro k hk; apply if_neg; intro he; apply hk; simp [S,he])
    have hne : (magnonFourier hd f).val ≠ 0 := by
      intro h; apply hf
      apply (magnonFourier hd).injective
      apply Subtype.ext
      simpa using h
    refine ⟨⟨_,hmem.1,hne, ?_⟩,?_⟩
    · exact Module.End.mem_eigenspace_iff.mp hmem.2
    · rintro e ⟨v,hv,hne',hev⟩
      let g := (magnonFourier hd).symm ⟨v,hv⟩
      have hg : (magnonFourier hd g).val = v := by simp [g]
      have hg' : g ≠ 0 := by
        intro h; apply hne'; rw [← hg,h,map_zero]; rfl
      have hall : ∀ k, dispersion N d k ≠ e → g k = 0 :=
        (magnonH_iff (by omega) hd g e).mp (by simpa [hg] using hev)
      by_contra! hh
      apply hg'
      funext k; apply hall; exact ne_of_gt (hh.trans_le (hmin k))
  have hpval : p.val = N/2 := ZMod.val_natCast_of_lt (by omega)
  have hqval : q.val = N/2+1 := ZMod.val_natCast_of_lt (by omega)
  have hpq : p ≠ q := by intro h; have hh := congrArg ZMod.val h; omega
  have hneg : -p = q := by
    obtain ⟨n,hn⟩ := ho
    apply neg_eq_iff_add_eq_zero.mpr
    change (N/2:ℕ) + ((N/2+1:ℕ) : ZMod N) = 0
    rw [← Nat.cast_add,show N/2+(N/2+1)=N by omega,ZMod.natCast_self]
  have hplus : ((N+1)/2 : ℕ) = N/2+1 := by obtain ⟨n,hn⟩ := ho; omega
  have dimS : Fintype.card S = 2 := by
    rw [Set.fintypeCard_eq_ncard]
    exact Set.ncard_pair hpq
  refine ⟨E,hleast,?_,?_,?_⟩
  · rw [← (modeEquiv hd (lowestSpace N d 1 E) inf_le_left S heq).finrank_eq,SpinFourier.dim_supported,dimS]
  · have hq' : (((N+1)/2:ℕ):ZMod N) = q := by simp [hplus,q]
    have hiff (f : ZMod N → ℂ) :
        (magnonFourier hd f).val ∈ lowestSpace N d 1 E ⊓ shiftSpace N d ((N+1)/2 : ℕ) ↔
        ∀ k ∉ ({p}:Set (ZMod N)), f k = 0 := by
      change (magnonFourier hd f).val ∈ lowestSpace N d 1 E ∧
        (magnonFourier hd f).val ∈ Module.End.eigenspace (Matrix.toLin' (shift N d)) _ ↔ _
      rw [heq, Module.End.mem_eigenspace_iff]
      change _ ∧ (shift N d).mulVec (magnonFourier hd f).val = _ ↔ _
      rw [magnonT_iff hd]
      simp only [Int.cast_natCast]
      rw [hq']
      have hk (k : ZMod N) : -k = q ↔ k = p := by rw [← hneg,neg_inj]
      simp only [ne_eq,hk,Set.mem_singleton_iff]
      refine ⟨And.right,fun h => ⟨?_,h⟩⟩
      intro k hk'; apply h; intro hkp; apply hk'; simp [S,hkp]
    let U := lowestSpace N d 1 E ⊓ shiftSpace N d ((N+1)/2 : ℕ)
    have hu : U ≤ sector N d 1 := inf_le_left.trans (show lowestSpace N d 1 E ≤ _ from inf_le_left)
    calc
      Module.finrank ℂ U = Module.finrank ℂ (SpinFourier.supported {p}) := (modeEquiv hd U hu {p} hiff).finrank_eq.symm
      _ = 1 := by rw [SpinFourier.dim_supported, Set.fintypeCard_eq_ncard,Set.ncard_singleton]
  · have hq' : -(((N+1)/2:ℕ):ZMod N) = p := by
      rw [hplus]; change -q = p; rw [← hneg,neg_neg]
    have hiff (f : ZMod N → ℂ) :
        (magnonFourier hd f).val ∈ lowestSpace N d 1 E ⊓ shiftSpace N d (-((N+1)/2 : ℕ) : ℤ) ↔
        ∀ k ∉ ({q}:Set (ZMod N)), f k = 0 := by
      change (magnonFourier hd f).val ∈ lowestSpace N d 1 E ∧
        (magnonFourier hd f).val ∈ Module.End.eigenspace (Matrix.toLin' (shift N d)) _ ↔ _
      rw [heq, Module.End.mem_eigenspace_iff]
      change _ ∧ (shift N d).mulVec (magnonFourier hd f).val = _ ↔ _
      rw [magnonT_iff hd]
      simp only [Int.cast_neg,Int.cast_natCast]
      rw [hq']
      have hk (k : ZMod N) : -k = p ↔ k = q := by rw [← neg_neg p,neg_inj, hneg]
      simp only [ne_eq,hk,Set.mem_singleton_iff]
      refine ⟨And.right,fun h => ⟨?_,h⟩⟩
      intro k hk'; apply h; intro hkq; apply hk'; simp [S,hkq]
    let U := lowestSpace N d 1 E ⊓ shiftSpace N d (-(((N+1)/2 : ℕ):ℤ))
    have hu : U ≤ sector N d 1 := inf_le_left.trans (show lowestSpace N d 1 E ≤ _ from inf_le_left)
    calc
      Module.finrank ℂ U = Module.finrank ℂ (SpinFourier.supported {q}) := (modeEquiv hd U hu {q} hiff).finrank_eq.symm
      _ = 1 := by rw [SpinFourier.dim_supported, Set.fintypeCard_eq_ncard,Set.ncard_singleton]



private theorem sm_transpose {d : ℕ} (a b : Fin d) : sm d a b = sp d b a := by
  simp only [sm,Matrix.conjTranspose_apply,sp,Matrix.of_apply]
  split_ifs <;> simp

private theorem sp_conj {d : ℕ} (a b : Fin d) : star (sp d a b) = sp d a b := by
  simp only [sp, Matrix.of_apply]
  split_ifs <;> simp

private theorem exchange_symm {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (σ τ : Fin N → Fin d) : exchange d i j σ τ = star (exchange d i j τ σ) := by
  classical
  have heq : (∀ k, k ≠ i → k ≠ j → σ k = τ k) ↔ (∀ k, k ≠ i → k ≠ j → τ k = σ k) :=
    ⟨fun h k hki hkj => (h k hki hkj).symm,fun h k hki hkj => (h k hki hkj).symm⟩
  rw [exchange_apply i j hij,exchange_apply i j hij]
  by_cases h : σ = τ
  · subst τ
    simp [sm_transpose,sp_conj,star_add,star_mul]
    ring
  · have h' := Ne.symm h
    by_cases hh : ∀ k, k ≠ i → k ≠ j → σ k = τ k
    · simp only [if_neg h, if_neg h', if_pos hh, if_pos (heq.mp hh),zero_add,sm_transpose,
        star_mul, star_add,sp_conj]
      norm_num
      ring
    · simp [h,h',hh,heq.not.mp hh]

theorem hamiltonian_hermitian {N d : ℕ} (hN : 2 ≤ N) : (hamiltonian N d).IsHermitian := by
  change (hamiltonian N d)ᴴ = hamiltonian N d
  ext σ τ
  simp only [Matrix.conjTranspose_apply,hamiltonian,Matrix.sum_apply]
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (exchange_symm i _ (ring_nofix hN i) σ τ).symm

private theorem exchange_relabel {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (e : Equiv.Perm (Fin N)) (σ τ : Fin N → Fin d) :
    exchange d i j (σ ∘ e) (τ ∘ e) = exchange d (e i) (e j) σ τ := by
  classical
  rw [exchange_apply i j hij,exchange_apply (e i) (e j) (e.injective.ne hij)]
  have he : σ ∘ e = τ ∘ e ↔ σ = τ :=
    ⟨fun h => funext fun k => by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun h (e.symm k),
      fun h => by rw [h]⟩
  have h2 : (∀ k, k ≠ i → k ≠ j → (σ ∘ e) k = (τ ∘ e) k) ↔
      ∀ k, k ≠ e i → k ≠ e j → σ k = τ k := by
    constructor
    · intro h k hi hj
      have h1 : e.symm k ≠ i := fun hh => hi (by rw [← hh,Equiv.apply_symm_apply])
      have h2 : e.symm k ≠ j := fun hh => hj (by rw [← hh,Equiv.apply_symm_apply])
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h _ h1 h2
    · intro h k hi hj; exact h _ (e.injective.ne hi) (e.injective.ne hj)
  simp only [Function.comp_apply] at h2
  simp only [he,h2,Function.comp_apply]

theorem hamiltonian_relabel {N d : ℕ} (hN : 2 ≤ N) (σ τ : Fin N → Fin d) :
    hamiltonian N d (σ ∘ finRotate N) (τ ∘ finRotate N) = hamiltonian N d σ τ := by
  simp only [hamiltonian,Matrix.sum_apply,exchange_relabel _ _ (ring_nofix hN _) (finRotate N)]
  exact Equiv.sum_comp (finRotate N) (fun i => exchange d i (finRotate N i) σ τ)

theorem shift_action {N d : ℕ} (v : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    (shift N d).mulVec v σ = v (σ ∘ finRotate N) := by
  classical
  simp only [shift,Matrix.mulVec,dotProduct,Matrix.of_apply]
  let τ := σ ∘ finRotate N
  have he : σ = τ ∘ (finRotate N).symm := by
    funext k; simp only [τ,Function.comp_apply,Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single τ]
  · rw [if_pos he,one_mul]
  · intro b _ hb; rw [if_neg]
    · simp
    · intro h; apply hb; funext k
      change b k = σ (finRotate N k)
      rw [h]
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
  · simp

theorem commute_shift {N d : ℕ} (hN : 2 ≤ N) (v : (Fin N → Fin d) → ℂ) :
    (hamiltonian N d).mulVec ((shift N d).mulVec v) =
      (shift N d).mulVec ((hamiltonian N d).mulVec v) := by
  classical
  funext σ
  rw [shift_action]
  change (∑ τ, hamiltonian N d σ τ * (shift N d).mulVec v τ) =
      ∑ τ, hamiltonian N d (σ ∘ finRotate N) τ * v τ
  simp_rw [shift_action]
  let rot : Equiv.Perm (Fin N → Fin d) := Equiv.arrowCongr (finRotate N).symm (Equiv.refl _)
  conv_rhs => rw [← Equiv.sum_comp rot]
  apply Finset.sum_congr rfl
  intro τ _
  have hrot : rot τ = τ ∘ finRotate N := rfl
  rw [hrot,hamiltonian_relabel hN]

private theorem sp_nonzero {d : ℕ} (a b : Fin d) (h : sp d a b ≠ 0) : (b : ℕ) = (a : ℕ)+1 := by
  by_contra hh; apply h; simp [sp,hh]

private theorem config_sum_eq {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (σ τ : Fin N → Fin d) (h : ∀ k, k ≠ i → k ≠ j → σ k = τ k)
    (hij' : (σ i : ℕ) + (σ j : ℕ) = (τ i : ℕ)+(τ j : ℕ)) :
    ∑ k, (σ k : ℕ) = ∑ k, (τ k : ℕ) := by
  classical
  have he : ∑ k ∈ (Finset.univ.erase i).erase j, (σ k : ℕ) =
      ∑ k ∈ (Finset.univ.erase i).erase j, (τ k : ℕ) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hk
    rw [h k hk.2 hk.1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add _ _ (show j ∈ Finset.univ.erase i by simp [Ne.symm hij]),
      ← Finset.sum_erase_add _ _ (show j ∈ Finset.univ.erase i by simp [Ne.symm hij])]
  omega

private theorem exchange_preserves {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (σ τ : Fin N → Fin d) (h : (∑ k, (σ k : ℕ)) ≠ ∑ k, (τ k : ℕ)) :
    exchange d i j σ τ = 0 := by
  classical
  have hne : σ ≠ τ := fun hh => h (by rw [hh])
  rw [exchange_apply i j hij,if_neg hne,zero_add]
  by_cases he : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · rw [if_pos he,sm_transpose,sm_transpose]
    have h1 : sp d (σ i) (τ i) * sp d (τ j) (σ j) = 0 := by
      by_contra hh
      have h1 := sp_nonzero _ _ (left_ne_zero_of_mul hh)
      have h2 := sp_nonzero _ _ (right_ne_zero_of_mul hh)
      exact h (config_sum_eq i j hij σ τ he (by omega))
    have h2 : sp d (τ i) (σ i) * sp d (σ j) (τ j) = 0 := by
      by_contra hh
      have h1 := sp_nonzero _ _ (left_ne_zero_of_mul hh)
      have h2 := sp_nonzero _ _ (right_ne_zero_of_mul hh)
      exact h (config_sum_eq i j hij σ τ he (by omega))
    rw [h1,h2,add_zero,mul_zero]
  · rw [if_neg he]

theorem sector_invariant_H {N d a : ℕ} (hN : 2 ≤ N) (v : (Fin N → Fin d) → ℂ)
    (hv : v ∈ sector N d a) : (hamiltonian N d).mulVec v ∈ sector N d a := by
  rw [sector_iff] at hv ⊢
  intro σ hσ
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro τ _
  by_cases ht : (∑ k, (τ k : ℕ)) = a
  · have hne : (∑ k, (σ k : ℕ)) ≠ ∑ k, (τ k : ℕ) := by rwa [ht]
    have hz : hamiltonian N d σ τ = 0 := by
      simp only [hamiltonian,Matrix.sum_apply,exchange_preserves _ _ (ring_nofix hN _) _ _ hne,Finset.sum_const_zero]
    rw [hz,zero_mul]
  · rw [hv τ ht,mul_zero]

theorem sector_invariant_T {N d a : ℕ} (v : (Fin N → Fin d) → ℂ)
    (hv : v ∈ sector N d a) : (shift N d).mulVec v ∈ sector N d a := by
  rw [sector_iff] at hv ⊢
  intro σ hσ
  rw [shift_action]
  apply hv
  have he := Equiv.sum_comp (finRotate N) (fun i : Fin N => (σ i : ℕ))
  change (∑ i, (σ (finRotate N i) : ℕ)) ≠ a
  rw [he]; exact hσ

private theorem shift_pow_action {N d : ℕ} (v : (Fin N → Fin d) → ℂ) (n : ℕ)
    (σ : Fin N → Fin d) :
    (((Matrix.toLin' (shift N d)) ^ n) v) σ = v (fun k => σ (((finRotate N) ^ n : Equiv.Perm (Fin N)) k)) := by
  induction n generalizing σ with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((shift N d).mulVec (((Matrix.toLin' (shift N d)) ^ n) v)) σ = _
    rw [shift_action,ih]
    congr 1
    funext k
    simp only [Function.comp_apply,pow_succ',Equiv.Perm.mul_apply]

theorem shift_pow_N {N d : ℕ} (hN : 2 ≤ N) :
    (Matrix.toLin' (shift N d)) ^ N = 1 := by
  have horder := (isCycle_finRotate_of_le hN).orderOf
  rw [support_finRotate_of_le hN,Finset.card_univ,Fintype.card_fin] at horder
  have hp := pow_orderOf_eq_one (finRotate N)
  rw [horder] at hp
  apply LinearMap.ext; intro v; funext σ
  rw [shift_pow_action,hp]
  rfl

private theorem lowestSpace_invariant_T {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ)
    (v : (Fin N → Fin d) → ℂ) (hv : v ∈ lowestSpace N d a E) :
    (shift N d).mulVec v ∈ lowestSpace N d a E := by
  refine ⟨sector_invariant_T v hv.1,?_⟩
  have he : (hamiltonian N d).mulVec v = (E : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv.2
  apply Module.End.mem_eigenspace_iff.mpr
  change (hamiltonian N d).mulVec ((shift N d).mulVec v) = _
  rw [commute_shift hN,he,Matrix.mulVec_smul]

private noncomputable def Tenergy {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ) :
    Module.End ℂ (lowestSpace N d a E) :=
  (Matrix.toLin' (shift N d)).restrict (fun v hv => lowestSpace_invariant_T hN E v hv)

private theorem Tenergy_pow {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ) (n : ℕ)
    (v : lowestSpace N d a E) :
    (((Tenergy hN E) ^ n) v).val = ((Matrix.toLin' (shift N d)) ^ n) v.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    change (Matrix.toLin' (shift N d)) (((Tenergy hN E)^n) v).val = _
    rw [ih]

private theorem Tenergy_semisimple {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ) :
    (Tenergy (d:=d) (a:=a) hN E).IsSemisimple := by
  have hp : (Tenergy (d:=d) (a:=a) hN E)^N = 1 := by
    apply LinearMap.ext; intro v
    apply Subtype.ext
    rw [Tenergy_pow,shift_pow_N hN]
    rfl
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X^N-Polynomial.C (1:ℂ))
  · exact (Polynomial.separable_X_pow_sub_C 1 (by exact_mod_cast (show N ≠ 0 by omega)) one_ne_zero).squarefree
  · simp [hp]

private theorem Tenergy_root {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ) (μ : ℂ)
    (hμ : (Tenergy (d:=d) (a:=a) hN E).HasEigenvalue μ) : μ^N = 1 := by
  obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).mp hμ
  have hv' := Module.End.mem_eigenspace_iff.mp hv
  have hf (n : ℕ) : ((Tenergy hN E)^n) v = μ^n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply,ih,_root_.map_smul,hv',smul_smul,pow_succ]
  have hh := hf N
  have hp := Tenergy_pow hN E N v
  rw [hh,shift_pow_N hN] at hp
  change (μ^N) • v.val = v.val at hp
  apply smul_left_injective ℂ (show v.val ≠ 0 by intro h; apply hne; exact Subtype.ext h)
  simpa using hp

private noncomputable def omegaMode (N : ℕ) (q : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)/(N : ℂ))

private noncomputable def modeSet (N a : ℕ) : Set ℂ :=
  if N ∣ a then {1} else {omegaMode N (a*(N+1)/2 : ℕ),omegaMode N (-((a*(N+1)/2 : ℕ):ℤ))}

private noncomputable def block (N d a : ℕ) (E : ℝ) (μ : ℂ) : Submodule ℂ ((Fin N → Fin d) → ℂ) :=
  lowestSpace N d a E ⊓ Module.End.eigenspace (Matrix.toLin' (shift N d)) μ

private theorem modeSet_nonempty (N a : ℕ) : (modeSet N a).Nonempty := by
  unfold modeSet; split_ifs <;> simp

private theorem mode_distinct {N a : ℕ} (hN : 2 ≤ N) (ho : Odd N) (hdiv : ¬N ∣ a) :
    omegaMode N (a*(N+1)/2 : ℕ) ≠ omegaMode N (-((a*(N+1)/2 : ℕ):ℤ)) := by
  haveI : NeZero N := ⟨by omega⟩
  let q := a*(N+1)/2
  intro h
  have hp : ZMod.stdAddChar (q : ZMod N) = omegaMode N (q : ℤ) := by
    simpa only [Int.cast_natCast,omegaMode] using (ZMod.stdAddChar_coe (N:=N) (q:ℤ))
  have hm : ZMod.stdAddChar (-(q : ZMod N)) = omegaMode N (-(q : ℤ)) := by
    simpa only [Int.cast_neg,Int.cast_natCast,omegaMode] using (ZMod.stdAddChar_coe (N:=N) (-(q:ℤ)))
  have hh : ZMod.stdAddChar (q : ZMod N) = ZMod.stdAddChar (-(q : ZMod N)) := by
    rw [hp,hm]; exact h
  have hinj : Function.Injective (ZMod.stdAddChar (N:=N)) := by
    intro i j h; exact ZMod.injective_toCircle (Subtype.ext h)
  have hq := hinj hh
  have htwo : (q : ZMod N) + (q : ZMod N) = 0 := by
    calc
      (q : ZMod N) + (q : ZMod N) = (q : ZMod N) + (-(q : ZMod N)) := congrArg ((q : ZMod N) + ·) hq
      _ = 0 := add_neg_cancel _
  have hn : 2*q = a*(N+1) := by
    obtain ⟨b,hb⟩ := ho
    have he : N+1 = 2*(b+1) := by omega
    dsimp [q]; rw [he,Nat.mul_left_comm a 2 (b+1),Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have ha : (a : ZMod N) = 0 := by
    have hcast := congrArg (fun n : ℕ => (n : ZMod N)) hn
    push_cast at hcast
    rw [ZMod.natCast_self,zero_add,mul_one] at hcast
    rw [two_mul,htwo] at hcast
    exact hcast.symm
  exact hdiv ((ZMod.natCast_eq_zero_iff a N).mp ha)

private theorem block_mem_equiv {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ) (μ : ℂ)
    (v : lowestSpace N d a E) :
    v ∈ Module.End.eigenspace (Tenergy hN E) μ ↔ v.val ∈ block N d a E μ := by
  rw [Module.End.mem_eigenspace_iff]
  change Tenergy hN E v = μ • v ↔ v.val ∈ lowestSpace N d a E ∧
    v.val ∈ Module.End.eigenspace (Matrix.toLin' (shift N d)) μ
  rw [and_iff_right v.property,Module.End.mem_eigenspace_iff]
  constructor
  · intro h; exact congrArg Subtype.val h
  · intro h; exact Subtype.ext h

private theorem block_exists_of_level {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ)
    (he : E ∈ sectorLevels N d a) :
    ∃ μ : ℂ, μ^N = 1 ∧ block N d a E μ ≠ ⊥ := by
  obtain ⟨v,hv,hne,hHv⟩ := he
  have hv' : v ∈ lowestSpace N d a E := ⟨hv,Module.End.mem_eigenspace_iff.mpr hHv⟩
  let w : lowestSpace N d a E := ⟨v,hv'⟩
  have hw : w ≠ 0 := fun h => hne (congrArg Subtype.val h)
  let T := Tenergy (d:=d) (a:=a) hN E
  have hs := (Tenergy_semisimple (d:=d) (a:=a) hN E).iSup_eigenspace_eq_top
  by_contra! h
  have hz (μ : ℂ) : Module.End.eigenspace T μ = ⊥ := by
    by_contra hm
    have hr := Tenergy_root (d:=d) (a:=a) hN E μ hm
    have hb := h μ hr
    apply hm
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' := (block_mem_equiv hN E μ x).mp hx
    rw [hb,Submodule.mem_bot] at hx'
    exact Subtype.ext hx'
  apply hw
  have ht : (⊤ : Submodule ℂ (lowestSpace N d a E)) = ⊥ := by rw [← hs]; simp [T,hz]
  have hw' : w ∈ (⊤ : Submodule ℂ (lowestSpace N d a E)) := Submodule.mem_top
  rwa [ht,Submodule.mem_bot] at hw'

private theorem block_disjoint {N d a : ℕ} (E : ℝ) {μ ν : ℂ} (hne : μ ≠ ν) :
    Disjoint (block N d a E μ) (block N d a E ν) := by
  rw [Submodule.disjoint_def]
  intro v h1 h2
  have hμ := Module.End.mem_eigenspace_iff.mp h1.2
  have hν := Module.End.mem_eigenspace_iff.mp h2.2
  by_contra hv
  exact hne (smul_left_injective ℂ hv (hμ.symm.trans hν))

private theorem span_expected {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ) (S : Set ℂ)
    (hout : ∀ μ, μ^N = 1 → μ ∉ S → block N d a E μ = ⊥) :
    lowestSpace N d a E = ⨆ μ ∈ S, block N d a E μ := by
  let U : Submodule ℂ ((Fin N → Fin d) → ℂ) := ⨆ μ ∈ S, block N d a E μ
  let T := Tenergy (d:=d) (a:=a) hN E
  have htop := (Tenergy_semisimple (d:=d) (a:=a) hN E).iSup_eigenspace_eq_top
  have hle : ∀ μ : ℂ, Module.End.eigenspace T μ ≤ U.comap (lowestSpace N d a E).subtype := by
    intro μ v hv
    have hx := (block_mem_equiv hN E μ v).mp hv
    change v.val ∈ U
    by_cases hm : μ ∈ S
    · exact (le_iSup_of_le μ (le_iSup_of_le hm le_rfl) : block N d a E μ ≤ U) hx
    · by_cases hv0 : v = 0
      · subst v; exact U.zero_mem
      · have hev : T.HasEigenvalue μ := (Submodule.ne_bot_iff _).mpr ⟨v,hv,hv0⟩
        have he := hout μ (Tenergy_root hN E μ hev) hm
        rw [he,Submodule.mem_bot] at hx
        rw [hx]; exact U.zero_mem
  apply le_antisymm
  · intro v hv
    have hh : (⊤ : Submodule ℂ (lowestSpace N d a E)) ≤ U.comap (lowestSpace N d a E).subtype := by
      rw [← htop]; exact iSup_le hle
    exact hh (show (⟨v,hv⟩ : lowestSpace N d a E) ∈ (⊤ : Submodule ℂ (lowestSpace N d a E)) from Submodule.mem_top)
  · exact iSup_le fun μ => iSup_le fun _ => inf_le_left


/-- The proposed lowest momentum blocks have a common lowest energy and a simple eigenspace
in each predicted momentum sector, checked independently of all other momenta. -/
private def OldH1 : Prop := ∀ N d a : ℕ, 5 ≤ N → Odd N → 2 ≤ d → 2 ≤ a → 2*a ≤ N*(d-1) →
  ∃ E : ℝ, (∀ μ ∈ modeSet N a, Module.finrank ℂ (block N d a E μ) = 1) ∧
    ∀ e < E, ∀ μ ∈ modeSet N a, block N d a e μ = ⊥

/-- The minimum energy of the predicted blocks is strictly below every energy in any other
momentum block. This is the remaining comparison of distinct momentum sectors. -/
private def OldH2 : Prop := ∀ N d a : ℕ, 5 ≤ N → Odd N → 2 ≤ d → 2 ≤ a → 2*a ≤ N*(d-1) →
  ∀ E : ℝ, (∀ μ ∈ modeSet N a, Module.finrank ℂ (block N d a E μ) = 1) →
    (∀ e < E, ∀ μ ∈ modeSet N a, block N d a e μ = ⊥) →
    ∀ μ, μ^N = 1 → μ ∉ modeSet N a → ∀ e ≤ E, block N d a e μ = ⊥

theorem oldMain : OldH1 → OldH2 → type_of% @OMA.S_heisenberg_spin_rings_odd_k_rule.main := by
  intro h1 h2 N d a hN ho hd ha
  by_cases ha0 : a = 0
  · subst a
    obtain ⟨E,hE,hfin,hT⟩ := vacuum_case (by omega : 2 ≤ N) hd
    exact ⟨E,hE,fun _ => ⟨hfin,hT⟩,fun h => False.elim (h (dvd_zero _))⟩
  by_cases ha1 : a = 1
  · subst a
    obtain ⟨E,hE,hfin,hT1,hT2⟩ := magnon_case hN ho hd
    refine ⟨E,hE,fun hh => ?_,fun _ => ?_⟩
    · have h := Nat.le_of_dvd (by decide : 0 < 1) hh
      omega
    · refine ⟨hfin, ?_, ?_⟩
      · change Module.finrank ℂ (↥(lowestSpace N d 1 E ⊓ shiftSpace N d ((1*(N+1)/2 : ℕ):ℤ))) = 1
        rw [show 1*(N+1)/2 = (N+1)/2 by omega]
        exact hT1
      · change Module.finrank ℂ ↥(lowestSpace N d 1 E ⊓ shiftSpace N d (-((1*(N+1)/2 : ℕ):ℤ))) = 1
        rw [show 1*(N+1)/2 = (N+1)/2 by omega]
        exact hT2
  have h2a : 2 ≤ a := by omega
  obtain ⟨E,hsimple,hwithin⟩ := h1 N d a hN ho hd h2a ha
  have hout := h2 N d a hN ho hd h2a ha E hsimple hwithin
  obtain ⟨μ,hμ⟩ := modeSet_nonempty N a
  have hne : block N d a E μ ≠ ⊥ := by
    intro h
    have hh := hsimple μ hμ
    rw [h,finrank_bot] at hh
    omega
  obtain ⟨v,hv,hvne⟩ := (Submodule.ne_bot_iff _).mp hne
  have hE : E ∈ sectorLevels N d a := ⟨v,hv.1.1,hvne,Module.End.mem_eigenspace_iff.mp hv.1.2⟩
  have hleast : IsLeast (sectorLevels N d a) E := ⟨hE,by
    intro e he
    by_contra! hlt
    obtain ⟨ν,hν,hne⟩ := block_exists_of_level (by omega : 2 ≤ N) e he
    by_cases hmem : ν ∈ modeSet N a
    · exact hne (hwithin e hlt ν hmem)
    · exact hne (hout ν hν hmem e hlt.le)⟩
  have hspan := span_expected (by omega : 2 ≤ N) E (modeSet N a) (fun μ hμ hm => hout μ hμ hm E le_rfl)
  refine ⟨E,hleast,?_ ,?_⟩
  · intro hdiv
    have hmode : modeSet N a = {1} := by simp [modeSet,hdiv]
    rw [hmode] at hspan
    have hs : lowestSpace N d a E = block N d a E 1 := by
      simpa only [iSup_singleton] using hspan
    have hdim := hsimple 1 (by simp [hmode])
    refine ⟨by rw [hs]; exact hdim,?_⟩
    intro w hw
    rw [hs] at hw
    have he := Module.End.mem_eigenspace_iff.mp hw.2
    simpa using he
  · intro hdiv
    let p := omegaMode N (a*(N+1)/2 : ℕ)
    let q := omegaMode N (-((a*(N+1)/2 : ℕ):ℤ))
    have hmode : modeSet N a = {p,q} := by simp [modeSet,hdiv,p,q]
    rw [hmode] at hspan
    have hs : lowestSpace N d a E = block N d a E p ⊔ block N d a E q := by
      simpa only [iSup_pair] using hspan
    have hp := hsimple p (by simp [hmode])
    have hq := hsimple q (by simp [hmode])
    have hdis := block_disjoint (N:=N) (d:=d) (a:=a) E (mode_distinct (by omega) ho hdiv)
    have hfin : Module.finrank ℂ (lowestSpace N d a E) = 2 := by
      rw [hs]
      have he := Submodule.finrank_sup_add_finrank_inf_eq (block N d a E p) (block N d a E q)
      rw [hdis.eq_bot,finrank_bot,add_zero,hp,hq] at he
      exact he
    exact ⟨hfin,hp,hq⟩


end OMA.R_heisenberg_spin_rings_odd_k_rule_R1
end


/-! Verified development module: A2PairBasis -/
section

open BigOperators Finset
namespace A2Basis

private def countPair {α : Type*} [DecidableEq α] (x y : α) (k : α) : ℕ :=
  (if k = x then 1 else 0) + (if k = y then 1 else 0)

theorem sum_countPair {α : Type*} [DecidableEq α] [Fintype α] (x y : α) :
    ∑ k, countPair x y k = 2 := by
  simp [countPair, Finset.sum_add_distrib]

lemma indicator_injective {α : Type*} [DecidableEq α] (x y : α)
    (h : ∀ k, (if k=x then (1:ℕ) else 0) = (if k=y then 1 else 0)) :
    x=y := by
  have h' := h x
  by_contra hn
  simp [hn] at h'

theorem countPair_injective_unordered {α : Type*} [DecidableEq α] (x y x' y' : α)
    (h : countPair x y = countPair x' y') :
    (x=x' ∧ y=y') ∨ (x=y' ∧ y=x') := by
  have hx := congrFun h x
  have hor : x=x' ∨ x=y' := by
    by_contra! hn
    simp [countPair,hn.1,hn.2] at hx
  rcases hor with hh|hh
  · subst x'
    left
    refine ⟨rfl,indicator_injective _ _ ?_⟩
    intro k
    have hk := congrFun h k
    simp only [countPair] at hk
    omega
  · subst y'
    right
    refine ⟨rfl,indicator_injective _ _ ?_⟩
    intro k
    have hk := congrFun h k
    simp only [countPair] at hk
    omega

/-- A two-excitation occupation configuration is an unordered pair, with repetition allowed. -/
theorem sum_two_pair {α : Type*} [DecidableEq α] [Fintype α] (f : α → ℕ)
    (h : ∑ k, f k = 2) : ∃ x y, f = countPair x y := by
  have hx : ∃ x, 0 < f x := by
    by_contra! hh
    have hh' : ∀ k, f k=0 := fun k => by have hk := hh k; omega
    simp [hh'] at h
  obtain ⟨x,hx⟩ := hx
  let g : α → ℕ := fun k => f k - (if k=x then 1 else 0)
  have hfg (k : α) : f k = g k + (if k=x then 1 else 0) := by
    by_cases hk : k=x
    · subst k; simp [g]; omega
    · simp [g,hk]
  have hgs : ∑ k, g k = 1 := by
    have he : (∑ k, f k) = (∑ k, g k) + 1 := by
      conv_lhs => arg 2; ext k; rw [hfg k]
      simp [Finset.sum_add_distrib]
    omega
  have hy : ∃ y, 0 < g y := by
    by_contra! hh
    have hh' : ∀ k, g k=0 := fun k => by have hk := hh k; omega
    simp [hh'] at hgs
  obtain ⟨y,hy⟩ := hy
  have hy1 : g y≤1 := by
    have he := Finset.single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
    omega
  have he : ∀ k, g k=if k=y then 1 else 0 := by
    intro k
    by_cases hk : k=y
    · subst k; simp; omega
    · simp only [hk,if_false]
      have he2 : g k+g y≤∑ j,g j := by
        rw [← Finset.sum_pair hk]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
  refine ⟨x,y,?_⟩
  funext k
  rw [hfg k,he k,countPair]
  omega

-- Work with an odd cyclic site set of size 2L+1.
private abbrev Ring (L : ℕ) := ZMod (2*L+1)

private noncomputable def half (L : ℕ) : Ring L := (L+1:ℕ)

lemma two_half (L : ℕ) : (2 : Ring L) * half L = 1 := by
  unfold half
  norm_cast
  have h : 2*(L+1)=(2*L+1)+1 := by omega
  rw [h,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add]

private noncomputable def leftSite (L : ℕ) (c : Ring L) (r : Fin (L+1)) : Ring L :=
  c - half L * (r.val : Ring L)

private noncomputable def rightSite (L : ℕ) (c : Ring L) (r : Fin (L+1)) : Ring L :=
  c + half L * (r.val : Ring L)

private noncomputable def configuration (L : ℕ) (c : Ring L) (r : Fin (L+1)) : Ring L → ℕ :=
  countPair (leftSite L c r) (rightSite L c r)

lemma site_diff (L : ℕ) (c : Ring L) (r : Fin (L+1)) :
    rightSite L c r - leftSite L c r = (r.val : Ring L) := by
  unfold leftSite rightSite
  calc
    _ = (2 * half L) * (r.val : Ring L) := by ring
    _ = _ := by rw [two_half,one_mul]

lemma site_sum (L : ℕ) (c : Ring L) (r : Fin (L+1)) :
    leftSite L c r + rightSite L c r = 2*c := by
  unfold leftSite rightSite
  ring

lemma radius_cast_inj (L : ℕ) (r r' : Fin (L+1))
    (h : (r.val : Ring L)=(r'.val : Ring L)) : r=r' := by
  apply Fin.ext
  have h' := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega : r.val < 2*L+1),
      ZMod.val_natCast_of_lt (by omega : r'.val < 2*L+1)] at h'
  exact h'

lemma radius_cast_neg (L : ℕ) (r r' : Fin (L+1))
    (h : (r.val : Ring L) = -(r'.val : Ring L)) : r=r' := by
  have hh : ((r.val+r'.val : ℕ) : Ring L)=0 := by
    rw [Nat.cast_add,h,neg_add_cancel]
  have h' := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt (by omega : r.val+r'.val < 2*L+1),ZMod.val_zero] at h'
  apply Fin.ext
  omega

theorem configuration_injective (L : ℕ) :
    Function.Injective (fun p : Ring L × Fin (L+1) => configuration L p.1 p.2) := by
  rintro ⟨c,r⟩ ⟨c',r'⟩ h
  have hh := countPair_injective_unordered _ _ _ _ h
  have hs : 2*c = 2*c' := by
    rw [← site_sum L c r,← site_sum L c' r']
    rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂,add_comm]
  have hc : c=c' := by
    calc
      c = (2*half L)*c := by rw [two_half,one_mul]
      _ = half L*(2*c) := by ring
      _ = half L*(2*c') := by rw [hs]
      _ = (2*half L)*c' := by ring
      _ = c' := by rw [two_half,one_mul]
  have hr : r=r' := by
    rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · apply radius_cast_inj L
      rw [← site_diff L c r,← site_diff L c' r',h₁,h₂]
    · apply radius_cast_neg L
      rw [← site_diff L c r,← site_diff L c' r',h₁,h₂]
      ring
  exact Prod.ext hc hr

lemma canonical_radius (L : ℕ) (a : Ring L) :
    ∃ r : Fin (L+1), a=(r.val : Ring L) ∨ a=-(r.val : Ring L) := by
  by_cases h : a.val ≤ L
  · exact ⟨⟨a.val,by omega⟩,Or.inl (ZMod.natCast_zmod_val a).symm⟩
  · have ha : a≠0 := by intro hz; simp [hz] at h
    letI : NeZero a := ⟨ha⟩
    have hneg := ZMod.val_neg_of_ne_zero a
    have hv := ZMod.val_lt a
    have hr : (-a).val < L+1 := by omega
    refine ⟨⟨(-a).val,hr⟩,Or.inr ?_⟩
    rw [ZMod.natCast_zmod_val,neg_neg]

lemma configuration_of_pair (L : ℕ) (x y : Ring L) :
    ∃ c : Ring L, ∃ r : Fin (L+1),
      configuration L c r = countPair x y := by
  let c := half L*(x+y)
  obtain ⟨r,hr|hr⟩ := canonical_radius L (y-x)
  · refine ⟨c,r,?_⟩
    have hl : leftSite L c r=x := by
      unfold leftSite c
      rw [← hr]
      calc
        _ = (2*half L)*x := by ring
        _ = x := by rw [two_half,one_mul]
    have hh : rightSite L c r=y := by
      unfold rightSite c
      rw [← hr]
      calc
        _ = (2*half L)*y := by ring
        _ = y := by rw [two_half,one_mul]
    rw [configuration,hl,hh]
  · refine ⟨c,r,?_⟩
    have hr' : (r.val : Ring L)=x-y := by
      calc
        _ = -(y-x) := by rw [hr,neg_neg]
        _ = _ := by ring
    have hl : leftSite L c r=y := by
      unfold leftSite c
      rw [hr']
      calc
        _ = (2*half L)*y := by ring
        _ = y := by rw [two_half,one_mul]
    have hh : rightSite L c r=x := by
      unfold rightSite c
      rw [hr']
      calc
        _ = (2*half L)*x := by ring
        _ = x := by rw [two_half,one_mul]
    rw [configuration,hl,hh]
    funext k
    simp [countPair,add_comm]

theorem configuration_surjective (L : ℕ) (f : Ring L → ℕ) (hf : ∑ k,f k=2) :
    ∃ p : Ring L × Fin (L+1), configuration L p.1 p.2=f := by
  obtain ⟨x,y,h⟩ := sum_two_pair f hf
  obtain ⟨c,r,h'⟩ := configuration_of_pair L x y
  exact ⟨⟨c,r⟩,h'.trans h.symm⟩

theorem configuration_shift (L : ℕ) (c : Ring L) (r : Fin (L+1)) (k : Ring L) :
    configuration L (c+1) r k = configuration L c r (k-1) := by
  have hl : leftSite L (c+1) r = leftSite L c r + 1 := by unfold leftSite; ring
  have hr : rightSite L (c+1) r = rightSite L c r + 1 := by unfold rightSite; ring
  simp only [configuration,countPair,hl,hr,sub_eq_iff_eq_add]

lemma countPair_comm {α : Type*} [DecidableEq α] (x y : α) :
    countPair x y = countPair y x := by
  funext k
  simp [countPair,add_comm]

lemma inward_left (L : ℕ) (c : Ring L) (r : Fin (L+1)) (hr : 0 < r.val) :
    countPair (leftSite L c r + 1) (rightSite L c r) =
      configuration L (c+half L) ⟨r.val-1,by omega⟩ := by
  have hc : (((r.val-1 : ℕ):Ring L)) = (r.val : Ring L)-1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hl : leftSite L (c+half L) ⟨r.val-1,by omega⟩ = leftSite L c r+1 := by
    simp only [leftSite]
    rw [hc]
    linear_combination two_half L
  have hh : rightSite L (c+half L) ⟨r.val-1,by omega⟩ = rightSite L c r := by
    simp only [rightSite]
    rw [hc]
    ring
  rw [configuration,hl,hh]

lemma inward_right (L : ℕ) (c : Ring L) (r : Fin (L+1)) (hr : 0 < r.val) :
    countPair (leftSite L c r) (rightSite L c r-1) =
      configuration L (c-half L) ⟨r.val-1,by omega⟩ := by
  have hc : (((r.val-1 : ℕ):Ring L)) = (r.val : Ring L)-1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hl : leftSite L (c-half L) ⟨r.val-1,by omega⟩ = leftSite L c r := by
    simp only [leftSite]
    rw [hc]
    ring
  have hh : rightSite L (c-half L) ⟨r.val-1,by omega⟩ = rightSite L c r-1 := by
    simp only [rightSite]
    rw [hc]
    linear_combination -two_half L
  rw [configuration,hl,hh]

lemma outward_left (L : ℕ) (c : Ring L) (r : Fin (L+1)) (hr : r.val < L) :
    countPair (leftSite L c r-1) (rightSite L c r) =
      configuration L (c-half L) ⟨r.val+1,by omega⟩ := by
  have hl : leftSite L (c-half L) ⟨r.val+1,by omega⟩ = leftSite L c r-1 := by
    simp only [leftSite,Nat.cast_add,Nat.cast_one]
    linear_combination -two_half L
  have hh : rightSite L (c-half L) ⟨r.val+1,by omega⟩ = rightSite L c r := by
    simp only [rightSite,Nat.cast_add,Nat.cast_one]
    ring
  rw [configuration,hl,hh]

lemma outward_right (L : ℕ) (c : Ring L) (r : Fin (L+1)) (hr : r.val < L) :
    countPair (leftSite L c r) (rightSite L c r+1) =
      configuration L (c+half L) ⟨r.val+1,by omega⟩ := by
  have hl : leftSite L (c+half L) ⟨r.val+1,by omega⟩ = leftSite L c r := by
    simp only [leftSite,Nat.cast_add,Nat.cast_one]
    ring
  have hh : rightSite L (c+half L) ⟨r.val+1,by omega⟩ = rightSite L c r+1 := by
    simp only [rightSite,Nat.cast_add,Nat.cast_one]
    linear_combination two_half L
  rw [configuration,hl,hh]

lemma ring_modulus (L : ℕ) : (2 : Ring L)*(L:Ring L)+1=0 := by
  have h : ((2*L+1:ℕ):Ring L)=0 := ZMod.natCast_self _
  push_cast at h
  exact h

lemma outward_left_end (L : ℕ) (c : Ring L) :
    countPair (leftSite L c ⟨L,by omega⟩-1) (rightSite L c ⟨L,by omega⟩) =
      configuration L (c-half L) ⟨L,by omega⟩ := by
  let r : Fin (L+1) := ⟨L,by omega⟩
  have hl : leftSite L (c-half L) r = rightSite L c r := by
    simp only [leftSite,rightSite,r]
    linear_combination -(half L)*ring_modulus L
  have hh : rightSite L (c-half L) r = leftSite L c r-1 := by
    simp only [rightSite,leftSite,r]
    linear_combination (half L)*ring_modulus L - two_half L
  change _ = configuration L (c-half L) r
  rw [configuration,hl,hh,countPair_comm]

lemma outward_right_end (L : ℕ) (c : Ring L) :
    countPair (leftSite L c ⟨L,by omega⟩) (rightSite L c ⟨L,by omega⟩+1) =
      configuration L (c+half L) ⟨L,by omega⟩ := by
  let r : Fin (L+1) := ⟨L,by omega⟩
  have hl : leftSite L (c+half L) r = rightSite L c r+1 := by
    simp only [leftSite,rightSite,r]
    linear_combination -(half L)*ring_modulus L + two_half L
  have hh : rightSite L (c+half L) r = leftSite L c r := by
    simp only [rightSite,leftSite,r]
    linear_combination (half L)*ring_modulus L
  change _ = configuration L (c+half L) r
  rw [configuration,hl,hh,countPair_comm]

lemma indicator_adj_sum (L : ℕ) (x y : Ring L) :
    (∑ k : Ring L, (if k=x then (1:ℕ) else 0)*(if k+1=y then (1:ℕ) else 0)) =
      if x+1=y then 1 else 0 := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem neighbor_occupation (L : ℕ) (hL : 2 ≤ L) (p : Ring L × Fin (L+1)) :
    ∑ k : Ring L, configuration L p.1 p.2 k * configuration L p.1 p.2 (k+1) =
      if p.2.val=1 then 1 else 0 := by
  let x := leftSite L p.1 p.2
  let y := rightSite L p.1 p.2
  have h1 : y-x=(p.2.val : Ring L) := site_diff L p.1 p.2
  have hvone : (1:Ring L).val = 1 := by
    exact ZMod.val_natCast_of_lt (by omega : 1 < 2*L+1)
  have hone : (1:Ring L) ≠ 0 := by
    intro h
    have hh := congrArg ZMod.val h
    rw [hvone,ZMod.val_zero] at hh
    omega
  have hxx : x+1 ≠ x := by intro h; apply hone; exact add_left_cancel (h.trans (add_zero x).symm)
  have hyy : y+1 ≠ y := by intro h; apply hone; exact add_left_cancel (h.trans (add_zero y).symm)
  have hxy : x+1=y ↔ p.2.val=1 := by
    constructor
    · intro h
      have hh : (p.2.val : Ring L)=1 := by rw [←h1,←h]; ring
      have hv := congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt (by have := p.2.isLt; omega : p.2.val < 2*L+1),
          hvone] at hv
      exact hv
    · intro h
      rw [h] at h1
      have he : y-x = 1 := by simpa using h1
      linear_combination -he
  have hyx : y+1 ≠ x := by
    intro h
    have hh : ((p.2.val+1:ℕ):Ring L)=0 := by
      rw [Nat.cast_add,Nat.cast_one,←h1,←h]
      ring
    have hv := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt (by have := p.2.isLt; omega : p.2.val+1 < 2*L+1),ZMod.val_zero] at hv
    omega
  change ∑ k : Ring L, countPair x y k * countPair x y (k+1) = _
  simp only [countPair,add_mul,mul_add,Finset.sum_add_distrib,indicator_adj_sum,hxx,hyy,hyx,if_false,zero_add,add_zero,hxy]

private def moveCount {α : Type*} [DecidableEq α] (f : α → ℕ) (x z : α) (k : α) : ℕ :=
  if k=x then f k-1 else if k=z then f k+1 else f k

theorem moveCount_pair {α : Type*} [DecidableEq α] (x y z : α) (hxz : x ≠ z) :
    moveCount (countPair x y) x z = countPair z y := by
  funext k
  unfold moveCount countPair
  by_cases hk : k=x
  · subst k
    simp [hxz]
  by_cases hz : k=z
  · subst k
    simp [hxz.symm]
    omega
  · simp [hk,hz]

lemma countPair_positive_iff {α : Type*} [DecidableEq α] (x y k : α) :
    0 < countPair x y k ↔ k=x ∨ k=y := by
  unfold countPair
  split_ifs <;> simp_all

lemma countPair_le_one {α : Type*} [DecidableEq α] (x y k : α) (hxy : x ≠ y) :
    countPair x y k ≤ 1 := by
  unfold countPair
  split_ifs <;> simp_all

lemma donor_acceptor_bound {α : Type*} [DecidableEq α] (x y z : α) (hxz : x ≠ z) :
    0 < countPair x y x ∧ countPair x y z ≤ 1 := by
  unfold countPair
  simp [hxz.symm]
  split_ifs <;> omega

end A2Basis


end


/-! Verified development module: A2PositiveComparison -/
section

open BigOperators Finset
namespace A2Comparison

private noncomputable def bond (b : ℝ) (i : ℕ) : ℝ := if i = 0 then b else 1

private noncomputable def act (L : ℕ) (b u t e : ℝ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((if i = 1 then u else 0) + (if i = L then e else 0)) * x i
  - (if i = 0 then 0 else t * bond b (i-1) * x (i-1))
  - (if i = L then 0 else t * bond b i * x (i+1))

lemma sum_prev (L : ℕ) (b t : ℝ) (x y : ℕ → ℝ) :
    ∑ i ∈ range (L+1), x i * (if i = 0 then 0 else t * bond b (i-1) * y (i-1)) =
    ∑ i ∈ range L, t * bond b i * x (i+1) * y i := by
  rw [Finset.sum_range_succ']
  simp only [if_true, mul_zero, add_zero, Nat.succ_ne_zero, if_false,
    Nat.add_sub_cancel, Nat.succ_eq_add_one]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma sum_next (L : ℕ) (b t : ℝ) (x y : ℕ → ℝ) :
    ∑ i ∈ range (L+1), x i * (if i = L then 0 else t * bond b i * y (i+1)) =
    ∑ i ∈ range L, t * bond b i * x i * y (i+1) := by
  rw [Finset.sum_range_succ]
  simp only [if_true, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hi))]
  ring

theorem sum_symm (L : ℕ) (b u t e : ℝ) (x y : ℕ → ℝ) :
    ∑ i ∈ range (L+1), x i * act L b u t e y i =
    ∑ i ∈ range (L+1), y i * act L b u t e x i := by
  simp only [act, mul_sub, Finset.sum_sub_distrib, sum_prev, sum_next]
  have hd : (∑ i ∈ range (L+1), x i * (((if i = 1 then u else 0) +
      (if i = L then e else 0)) * y i)) =
      ∑ i ∈ range (L+1), y i * (((if i = 1 then u else 0) +
      (if i = L then e else 0)) * x i) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h1 : (∑ i ∈ range L, t * bond b i * x (i+1) * y i) =
      ∑ i ∈ range L, t * bond b i * y i * x (i+1) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 : (∑ i ∈ range L, t * bond b i * x i * y (i+1)) =
      ∑ i ∈ range L, t * bond b i * y (i+1) * x i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hd,h1,h2]
  ring

-- A positive-coordinate eigenvector can compare against any positive test vector.
theorem compare_strict (L : ℕ) (b u t e E C : ℝ) (v w : ℕ → ℝ)
    (hv : ∀ i ≤ L, 0 < v i) (hw : ∀ i ≤ L, 0 < w i)
    (heig : ∀ i ≤ L, act L b u t e v i = E * v i)
    (hle : ∀ i ≤ L, C * w i ≤ act L b u t e w i)
    (hstrict : ∃ i ≤ L, C * w i < act L b u t e w i) :
    C < E := by
  have hs : 0 < ∑ i ∈ range (L+1), v i * w i := by
    apply Finset.sum_pos
    · intro i hi
      exact mul_pos (hv _ (by simpa using Finset.mem_range.mp hi)) (hw _ (by simpa using Finset.mem_range.mp hi))
    · exact ⟨0, by simp⟩
  obtain ⟨j,hj,hjlt⟩ := hstrict
  have hsum : (∑ i ∈ range (L+1), v i * (C * w i)) <
      ∑ i ∈ range (L+1), v i * act L b u t e w i := by
    apply Finset.sum_lt_sum
    · intro i hi
      have hi' : i ≤ L := by simpa using Finset.mem_range.mp hi
      exact mul_le_mul_of_nonneg_left (hle i hi') (hv i hi').le
    · exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
        mul_lt_mul_of_pos_left hjlt (hv j hj)⟩
  rw [sum_symm] at hsum
  have hleft : (∑ i ∈ range (L+1), v i * (C * w i)) =
      C * ∑ i ∈ range (L+1), v i * w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hright : (∑ i ∈ range (L+1), w i * act L b u t e v i) =
      E * ∑ i ∈ range (L+1), v i * w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [heig i (by simpa using Finset.mem_range.mp hi)]
    ring
  rw [hleft,hright] at hsum
  exact lt_of_mul_lt_mul_right hsum hs.le

lemma act_zero {L : ℕ} (hL : 2 ≤ L) (b u t e : ℝ) (x : ℕ → ℝ) :
    act L b u t e x 0 = -t * b * x 1 := by
  simp [act, bond, show 0 ≠ L by omega]

lemma act_one {L : ℕ} (hL : 2 ≤ L) (b u t e : ℝ) (x : ℕ → ℝ) :
    act L b u t e x 1 = u * x 1 - t * b * x 0 - t * x 2 := by
  simp [act, bond, show 1 ≠ L by omega]

lemma act_mid {L i : ℕ} (hi : 2 ≤ i) (hiL : i < L) (b u t e : ℝ) (x : ℕ → ℝ) :
    act L b u t e x i = -t * x (i-1) - t * x (i+1) := by
  simp [act, bond, show i ≠ 1 by omega, Nat.ne_of_lt hiL, show i ≠ 0 by omega,
    show i-1 ≠ 0 by omega]

lemma act_end {L : ℕ} (hL : 2 ≤ L) (b u t e : ℝ) (x : ℕ → ℝ) :
    act L b u t e x L = e * x L - t * x (L-1) := by
  simp [act, bond, show L ≠ 1 by omega, show L ≠ 0 by omega,
    show L-1 ≠ 0 by omega]

lemma act_neg (L : ℕ) (b u t e : ℝ) (x : ℕ → ℝ) (i : ℕ) :
    act L b (-u) (-t) (-e) x i = -act L b u t e x i := by
  unfold act
  split_ifs <;> ring

lemma compare_strict_rev (L : ℕ) (b u t e E C : ℝ) (v w : ℕ → ℝ)
    (hv : ∀ i ≤ L, 0 < v i) (hw : ∀ i ≤ L, 0 < w i)
    (heig : ∀ i ≤ L, act L b u t e v i = E * v i)
    (hle : ∀ i ≤ L, act L b u t e w i ≤ C * w i)
    (hstrict : ∃ i ≤ L, act L b u t e w i < C * w i) :
    E < C := by
  have h := compare_strict L b (-u) (-t) (-e) (-E) (-C) v w hv hw
    (by intro i hi; rw [act_neg,heig i hi]; ring)
    (by intro i hi; rw [act_neg]; linarith [hle i hi])
    (by obtain ⟨i,hi,h⟩ := hstrict; refine ⟨i,hi,?_⟩; rw [act_neg]; linarith)
  linarith

private noncomputable def test (z : ℝ) (i : ℕ) : ℝ := if i = 0 then z else 1

lemma A_energy_bounds {L : ℕ} (hL : 2 ≤ L)
    {b u t E : ℝ} (hb : 0 < b) (hu : 0 < u) (hu1 : u < 1)
    (ht : 1/2 < t) (hb2 : b*b = 2*(1-u))
    (v : ℕ → ℝ) (hv : ∀ i ≤ L, 0 < v i)
    (heig : ∀ i ≤ L, act L b u t (-t) v i = E * v i) :
    -2*t < E ∧ E < -2*t*(1-u) := by
  have ht0 : 0 < t := by linarith
  have hz : ∀ z : ℝ, 0 < z → ∀ i ≤ L, 0 < test z i := by
    intro z h i _
    by_cases hi : i=0 <;> simp [test,hi,h]
  have ha0 (z : ℝ) : act L b u t (-t) (test z) 0 = -t*b := by
    rw [act_zero hL]; simp [test]
  have ha1 (z : ℝ) : act L b u t (-t) (test z) 1 = u-t*b*z-t := by
    rw [act_one hL]; simp [test]
  have ham (z : ℝ) (i : ℕ) (hi : 2 ≤ i) (hiL : i < L) :
      act L b u t (-t) (test z) i = -2*t := by
    rw [act_mid hi hiL]; simp [test, show i-1 ≠ 0 by omega, show i+1 ≠ 0 by omega]; ring
  have haL (z : ℝ) : act L b u t (-t) (test z) L = -2*t := by
    rw [act_end hL]; simp [test, show L ≠ 0 by omega, show L-1 ≠ 0 by omega]; ring
  constructor
  · apply compare_strict L b u t (-t) E (-2*t) v (test (b/2)) hv (hz _ (by positivity)) heig
    · intro i hi
      by_cases h0 : i=0
      · subst i; rw [ha0]; simp [test]; ring_nf; rfl
      by_cases h1 : i=1
      · subst i; rw [ha1]; simp [test]
        nlinarith [mul_pos ht0 hu]
      by_cases h : i=L
      · subst i; rw [haL]; simp [test, show L ≠ 0 by omega]
      · rw [ham _ _ (by omega) (by omega)]; simp [test,h0]
    · refine ⟨1,by omega,?_⟩
      rw [ha1]; simp [test]
      nlinarith [mul_pos ht0 hu]
  · let z := b/(2*(1-u))
    have hzpos : 0 < z := by dsimp [z]; positivity
    have hbz : b*z = 1 := by
      dsimp [z]
      field_simp [show 1-u ≠ 0 by linarith]
      linarith [hb2]
    have hprod : -2*t*(1-u)*z = -t*b := by
      dsimp [z]; field_simp [show 1-u ≠ 0 by linarith]
    apply compare_strict_rev L b u t (-t) E (-2*t*(1-u)) v (test z) hv (hz _ hzpos) heig
    · intro i hi
      by_cases h0 : i=0
      · subst i; rw [ha0]; simp [test]; linarith
      by_cases h1 : i=1
      · subst i; rw [ha1]; simp [test]
        have hz' : t*b*z = t := by rw [mul_assoc,hbz,mul_one]
        rw [hz']; nlinarith [mul_pos (show 0 < 2*t-1 by linarith) hu]
      by_cases h : i=L
      · subst i; rw [haL]; simp [test,show L ≠ 0 by omega]
        nlinarith [mul_pos ht0 hu]
      · rw [ham _ _ (by omega) (by omega)]; simp [test,h0]
        nlinarith [mul_pos ht0 hu]
    · refine ⟨1,by omega,?_⟩
      rw [ha1]; simp [test]
      have hz' : t*b*z = t := by rw [mul_assoc,hbz,mul_one]
      rw [hz']; nlinarith [mul_pos (show 0 < 2*t-1 by linarith) hu]

lemma A_monotone {L : ℕ} (hL : 2 ≤ L) {b u t E : ℝ} (ht : 0 < t) (hE : -2*t ≤ E)
    (v : ℕ → ℝ) (hv : ∀ i, 1 ≤ i → i ≤ L → 0 < v i)
    (heig : ∀ i ≤ L, act L b u t (-t) v i = E*v i) :
    ∀ i, 2 ≤ i → i ≤ L → v (i-1) ≤ v i := by
  intro i hi hiL
  refine Nat.decreasingInduction' (P := fun j => v (j-1) ≤ v j) (fun j hjL hij hj => ?_) hiL ?_
  ·
    have hj2 : 2 ≤ j := by omega
    have he := heig j (le_of_lt hjL)
    rw [act_mid hj2 hjL] at he
    have hnext : v j ≤ v (j+1) := by simpa using hj
    have hmul := mul_le_mul_of_nonneg_left hnext ht.le
    have hmE := mul_le_mul_of_nonneg_right hE (hv j (by omega) (le_of_lt hjL)).le
    apply le_of_mul_le_mul_left _ ht
    linarith
  · have he := heig L (le_refl _)
    rw [act_end hL] at he
    have hmE := mul_le_mul_of_nonneg_right hE (hv L (by omega) (le_refl _)).le
    apply le_of_mul_le_mul_left _ ht
    linarith

lemma A_first_bond {L : ℕ} (hL : 2 ≤ L) {b u t E : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hb2 : b*b=2*(1-u)) (hE : E < -2*t*(1-u))
    (v : ℕ → ℝ) (hv : ∀ i ≤ L, 0 < v i)
    (heig : ∀ i ≤ L, act L b u t (-t) v i = E*v i) :
    b*v 0 < v 1 := by
  have he := heig 0 (by omega)
  rw [act_zero hL] at he
  have hE' := mul_lt_mul_of_pos_right hE (hv 0 (by omega))
  apply lt_of_mul_lt_mul_left _ (mul_pos ht hb).le
  have heq : t*b*(b*v 0) = 2*t*(1-u)*v 0 := by
    calc
      _ = t*(b*b)*v 0 := by ring
      _ = _ := by rw [hb2]; ring
  rw [heq]
  linarith

lemma cos_prev (g : ℝ) (i : ℕ) (hi : 1 ≤ i) :
    Real.cos (g*((i-1 : ℕ):ℝ)) =
      Real.cos (g*i)*Real.cos g + Real.sin (g*i)*Real.sin g := by
  rw [Nat.cast_sub hi, Nat.cast_one]
  rw [show g*((i:ℝ)-1)=g*i-g by ring, Real.cos_sub]

lemma cos_next (g : ℝ) (i : ℕ) :
    Real.cos (g*((i+1 : ℕ):ℝ)) =
      Real.cos (g*i)*Real.cos g - Real.sin (g*i)*Real.sin g := by
  push_cast
  rw [show g*((i:ℝ)+1)=g*i+g by ring, Real.cos_add]

theorem two_magnon_compare {L : ℕ} (hL : 2 ≤ L)
    {b u g EA EB : ℝ} (hb : 0 < b) (hu : 0 < u) (hu1 : u < 1)
    (hb2 : b*b=2*(1-u))
    (hg : 0 < g) (hgL : g*(2*(L:ℝ)+1)=Real.pi)
    (v z : ℕ → ℝ) (hv : ∀ i ≤ L, 0 < v i) (hz : ∀ i ≤ L, 0 < z i)
    (hA : ∀ i ≤ L, act L b u (Real.cos g) (-Real.cos g) v i = EA*v i)
    (hB : ∀ i ≤ L, act L b u 1 1 z i = EB*z i) :
    EA < EB := by
  let t := Real.cos g
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hgsmall : g < Real.pi/3 := by
    have h := mul_le_mul_of_nonneg_left hL' hg.le
    nlinarith
  have ht : 1/2 < t := by
    dsimp [t]
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hg.le (by linarith [Real.pi_pos]) hgsmall
  have ht0 : 0 < t := by linarith
  obtain ⟨hElow,hEhigh⟩ := A_energy_bounds hL hb hu hu1 ht hb2 v hv hA
  have hmono := A_monotone hL ht0 hElow.le v (fun i _ hi => hv i hi) hA
  have hbfirst := A_first_bond hL hb ht0 hb2 hEhigh v hv hA
  have hfirst : b*v 0 < v 2 := hbfirst.trans_le (hmono 2 (by omega) hL)
  let w : ℕ → ℝ := fun i => Real.cos (g*i)*v i
  have hangle (i : ℕ) (hi : i ≤ L) : 0 ≤ g*i ∧ g*i < Real.pi/2 := by
    have hi' : (i:ℝ)≤L := by exact_mod_cast hi
    have h := mul_le_mul_of_nonneg_left hi' hg.le
    constructor
    · positivity
    · nlinarith
  have hw : ∀ i ≤ L, 0 < w i := by
    intro i hi
    obtain ⟨h0,h1⟩ := hangle i hi
    exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],h1⟩) (hv i hi)
  have hs (i : ℕ) (hi : i ≤ L) : 0 ≤ Real.sin (g*i) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (hangle i hi).1 (by linarith [(hangle i hi).2,Real.pi_pos])
  have hsg : 0 < Real.sin g := Real.sin_pos_of_pos_of_lt_pi hg (by linarith [Real.pi_pos])
  have hD0 : act L b u 1 1 w 0 = EA*w 0 := by
    rw [act_zero hL]
    have he := hA 0 (by omega)
    rw [act_zero hL] at he
    simp [w]; linear_combination he
  have hD1 : act L b u 1 1 w 1 - EA*w 1 =
      (Real.sin g)^2 * (v 2-b*v 0) := by
    rw [act_one hL]
    have he := hA 1 (by omega)
    rw [act_one hL] at he
    simp [w]
    have hc : Real.cos (g*2) = Real.cos g^2-Real.sin g^2 := by
      rw [show g*2=g+g by ring,Real.cos_add]; ring
    rw [hc]
    linear_combination (Real.cos g)*he + (b*v 0)*(Real.sin_sq_add_cos_sq g)
  have hDmid (i : ℕ) (hi : 2 ≤ i) (hiL : i < L) :
      act L b u 1 1 w i - EA*w i =
        Real.sin g * Real.sin (g*i) * (v (i+1)-v (i-1)) := by
    rw [act_mid hi hiL]
    have he := hA i (le_of_lt hiL)
    rw [act_mid hi hiL] at he
    simp only [w,one_mul,neg_mul]
    rw [cos_prev g i (by omega),cos_next]
    linear_combination (Real.cos (g*i))*he
  have hcosend : Real.cos (g*((L+1:ℕ):ℝ)) = -Real.cos (g*L) := by
    push_cast
    rw [show g*((L:ℝ)+1)=Real.pi-g*L by linarith [hgL],Real.cos_pi_sub]
  have hDend : act L b u 1 1 w L - EA*w L =
      Real.sin g * Real.sin (g*L) * (v L-v (L-1)) := by
    rw [act_end hL]
    have he := hA L (le_refl _)
    rw [act_end hL] at he
    have hce := cos_next g L
    rw [hcosend] at hce
    simp only [w,one_mul]
    rw [cos_prev g L (by omega)]
    linear_combination Real.cos (g*L)*he - v L*hce
  apply compare_strict L b u 1 1 EB EA z w hz hw hB
  · intro i hi
    by_cases hi0 : i=0
    · subst i; exact (hD0).ge
    by_cases hi1 : i=1
    · subst i
      have hpos : 0 < Real.sin g^2*(v 2-b*v 0) := mul_pos (sq_pos_of_ne_zero hsg.ne') (sub_pos.mpr hfirst)
      linarith
    by_cases hiend : i=L
    · subst i
      have hnonneg : 0 ≤ Real.sin g * Real.sin (g*L) * (v L-v (L-1)) :=
        mul_nonneg (mul_nonneg hsg.le (hs L (le_refl _))) (sub_nonneg.mpr (hmono L hL (le_refl _)))
      linarith
    · have hi2 : 2 ≤ i := by omega
      have hiL : i < L := by omega
      have h1 := hmono i hi2 hi
      have h2 := hmono (i+1) (by omega) (by omega)
      have h3 : v (i-1) ≤ v (i+1) := h1.trans (by simpa using h2)
      have hnonneg : 0 ≤ Real.sin g * Real.sin (g*i) * (v (i+1)-v (i-1)) :=
        mul_nonneg (mul_nonneg hsg.le (hs i hi)) (sub_nonneg.mpr h3)
      linarith [hDmid i hi2 hiL]
  · refine ⟨1,by omega,?_⟩
    have hpos : 0 < Real.sin g^2*(v 2-b*v 0) := mul_pos (sq_pos_of_ne_zero hsg.ne') (sub_pos.mpr hfirst)
    linarith

/-- If the magnitude of hopping is no larger, and the end diagonal is no lower,
    the strictly positive eigenvector comparison excludes the other momentum. -/
theorem compare_other_block {L : ℕ} (hL : 2 ≤ L)
    {b u p t e EA EB : ℝ} (hb : 0 < b) (hpt : p ≤ t) (he : -t ≤ e)
    (hstrict : p < t ∨ -t < e)
    (v z : ℕ → ℝ) (hv : ∀ i ≤ L, 0 < v i) (hz : ∀ i ≤ L, 0 < z i)
    (hA : ∀ i ≤ L, act L b u t (-t) v i = EA*v i)
    (hB : ∀ i ≤ L, act L b u p e z i = EB*z i) :
    EA < EB := by
  apply compare_strict L b u p e EB EA z v hz hv hB
  · intro i hi
    have hAi := hA i hi
    by_cases h0 : i=0
    · subst i
      rw [act_zero hL] at hAi ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hpt) (mul_pos hb (hv 1 (by omega))).le]
    by_cases h1 : i=1
    · subst i
      rw [act_one hL] at hAi ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hpt) (mul_pos hb (hv 0 (by omega))).le,
        mul_nonneg (sub_nonneg.mpr hpt) (hv 2 hL).le]
    by_cases h : i=L
    · subst i
      rw [act_end hL] at hAi ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hpt) (hv (L-1) (by omega)).le,
        mul_nonneg (show 0 ≤ e+t by linarith) (hv L (le_refl _)).le]
    · have hi2 : 2 ≤ i := by omega
      have hiL : i < L := by omega
      rw [act_mid hi2 hiL] at hAi ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hpt) (hv (i-1) (by omega)).le,
        mul_nonneg (sub_nonneg.mpr hpt) (hv (i+1) (by omega)).le]
  · rcases hstrict with hp|he'
    · refine ⟨0,by omega,?_⟩
      have hAi := hA 0 (by omega)
      rw [act_zero hL] at hAi ⊢
      nlinarith [mul_pos (sub_pos.mpr hp) (mul_pos hb (hv 1 (by omega)))]
    · refine ⟨L,le_refl _,?_⟩
      have hAi := hA L (le_refl _)
      rw [act_end hL] at hAi ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hpt) (hv (L-1) (by omega)).le,
        mul_pos (show 0 < e+t by linarith) (hv L (le_refl _))]

theorem compare_strict_nonneg (L : ℕ) (b u t e E C : ℝ) (v w : ℕ → ℝ)
    (hv : ∀ i ≤ L, 0 ≤ v i) (hw : ∀ i ≤ L, 0 ≤ w i)
    (hs : 0 < ∑ i ∈ range (L+1), v i * w i)
    (heig : ∀ i ≤ L, act L b u t e v i = E * v i)
    (hle : ∀ i ≤ L, C * w i ≤ act L b u t e w i)
    (hstrict : ∃ i ≤ L, 0 < v i ∧ C * w i < act L b u t e w i) :
    C < E := by
  obtain ⟨j,hj,hjpos,hjlt⟩ := hstrict
  have hsum : (∑ i ∈ range (L+1), v i * (C * w i)) <
      ∑ i ∈ range (L+1), v i * act L b u t e w i := by
    apply Finset.sum_lt_sum
    · intro i hi
      have hi' : i ≤ L := by simpa using Finset.mem_range.mp hi
      exact mul_le_mul_of_nonneg_left (hle i hi') (hv i hi')
    · exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
        mul_lt_mul_of_pos_left hjlt hjpos⟩
  rw [sum_symm] at hsum
  have hleft : (∑ i ∈ range (L+1), v i * (C * w i)) =
      C * ∑ i ∈ range (L+1), v i * w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hright : (∑ i ∈ range (L+1), w i * act L b u t e v i) =
      E * ∑ i ∈ range (L+1), v i * w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [heig i (by simpa using Finset.mem_range.mp hi)]
    ring
  rw [hleft,hright] at hsum
  exact lt_of_mul_lt_mul_right hsum hs.le


theorem two_magnon_compare_half {L : ℕ} (hL : 2 ≤ L)
    {g EA EB : ℝ} (hg : 0 < g) (hgL : g*(2*(L:ℝ)+1)=Real.pi)
    (v z : ℕ → ℝ) (hv0 : v 0=0) (hz0 : z 0=0)
    (hv : ∀ i, 1 ≤ i → i ≤ L → 0 < v i) (hz : ∀ i, 1 ≤ i → i ≤ L → 0 < z i)
    (hA : ∀ i ≤ L, act L 0 1 (Real.cos g) (-Real.cos g) v i = EA*v i)
    (hB : ∀ i ≤ L, act L 0 1 1 1 z i = EB*z i) :
    EA < EB := by
  let t := Real.cos g
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hgsmall : g < Real.pi/3 := by
    have h := mul_le_mul_of_nonneg_left hL' hg.le
    nlinarith
  have ht : 1/2 < t := by
    dsimp [t]; rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hg.le (by linarith [Real.pi_pos]) hgsmall
  have ht0 : 0 < t := by linarith
  have hvn : ∀ i ≤ L, 0 ≤ v i := by
    intro i hi
    by_cases h : i=0
    · simp [h,hv0]
    · exact (hv i (by omega) hi).le
  have hzn : ∀ i ≤ L, 0 ≤ z i := by
    intro i hi
    by_cases h : i=0
    · simp [h,hz0]
    · exact (hz i (by omega) hi).le
  let f : ℕ → ℝ := test 0
  have hfn : ∀ i ≤ L, 0 ≤ f i := by
    intro i _
    unfold f test
    split_ifs <;> norm_num
  have hsum : 0 < ∑ i ∈ range (L+1), v i*f i := by
    apply Finset.sum_pos'
    · intro i hi
      have hi' : i ≤ L := by simpa using mem_range.mp hi
      exact mul_nonneg (hvn i hi') (hfn i hi')
    · refine ⟨1,mem_range.mpr (by omega),?_⟩
      simp [f,test]; exact hv 1 (by omega) (by omega)
  have hElow : -2*t < EA := by
    apply compare_strict_nonneg L 0 1 t (-t) EA (-2*t) v f hvn hfn hsum hA
    · intro i hi
      by_cases h0 : i=0
      · subst i; rw [act_zero hL]; simp [f,test]
      by_cases h1 : i=1
      · subst i; rw [act_one hL]; simp [f,test]; linarith
      by_cases h : i=L
      · subst i; rw [act_end hL]; simp [f,test,show L ≠ 0 by omega,show L-1 ≠ 0 by omega]; linarith
      · rw [act_mid (by omega) (by omega)]; simp [f,test,h0,show i-1 ≠ 0 by omega]; linarith
    · refine ⟨1,by omega,hv 1 (by omega) (by omega),?_⟩
      rw [act_one hL]; simp [f,test]; linarith
  have hmono := A_monotone hL ht0 hElow.le v hv hA
  let w : ℕ → ℝ := fun i => Real.cos (g*i)*v i
  have hangle (i : ℕ) (hi : i ≤ L) : 0 ≤ g*i ∧ g*i < Real.pi/2 := by
    have hi' : (i:ℝ)≤L := by exact_mod_cast hi
    have h := mul_le_mul_of_nonneg_left hi' hg.le
    constructor
    · positivity
    · nlinarith
  have hwpos : ∀ i, 1 ≤ i → i ≤ L → 0 < w i := by
    intro i hi hiL
    obtain ⟨h0,h1⟩ := hangle i hiL
    exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],h1⟩) (hv i hi hiL)
  have hw : ∀ i ≤ L, 0 ≤ w i := by
    intro i hi
    by_cases h : i=0
    · simp [w,h,hv0]
    · exact (hwpos i (by omega) hi).le
  have hs (i : ℕ) (hi : i ≤ L) : 0 ≤ Real.sin (g*i) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (hangle i hi).1 (by linarith [(hangle i hi).2,Real.pi_pos])
  have hsg : 0 < Real.sin g := Real.sin_pos_of_pos_of_lt_pi hg (by linarith [Real.pi_pos])
  have hD0 : act L 0 1 1 1 w 0 = EA*w 0 := by
    rw [act_zero hL]; simp [w,hv0]
  have hD1 : act L 0 1 1 1 w 1 - EA*w 1 = (Real.sin g)^2*v 2 := by
    rw [act_one hL]
    have he := hA 1 (by omega)
    rw [act_one hL] at he
    simp [w] at *
    have hc : Real.cos (g*2) = Real.cos g^2-Real.sin g^2 := by
      rw [show g*2=g+g by ring,Real.cos_add]; ring
    rw [hc]
    linear_combination Real.cos g * he
  have hDmid (i : ℕ) (hi : 2 ≤ i) (hiL : i < L) :
      act L 0 1 1 1 w i - EA*w i =
        Real.sin g * Real.sin (g*i) * (v (i+1)-v (i-1)) := by
    rw [act_mid hi hiL]
    have he := hA i (le_of_lt hiL)
    rw [act_mid hi hiL] at he
    simp only [w,one_mul,neg_mul]
    rw [cos_prev g i (by omega),cos_next]
    linear_combination (Real.cos (g*i))*he
  have hcosend : Real.cos (g*((L+1:ℕ):ℝ)) = -Real.cos (g*L) := by
    push_cast
    rw [show g*((L:ℝ)+1)=Real.pi-g*L by linarith [hgL],Real.cos_pi_sub]
  have hDend : act L 0 1 1 1 w L - EA*w L =
      Real.sin g * Real.sin (g*L) * (v L-v (L-1)) := by
    rw [act_end hL]
    have he := hA L (le_refl _)
    rw [act_end hL] at he
    have hce := cos_next g L
    rw [hcosend] at hce
    simp only [w,one_mul]
    rw [cos_prev g L (by omega)]
    linear_combination Real.cos (g*L)*he - v L*hce
  have hsum2 : 0 < ∑ i ∈ range (L+1), z i*w i := by
    apply Finset.sum_pos'
    · intro i hi
      have hi' : i ≤ L := by simpa using mem_range.mp hi
      exact mul_nonneg (hzn i hi') (hw i hi')
    · exact ⟨1,mem_range.mpr (by omega),mul_pos (hz 1 (by omega) (by omega)) (hwpos 1 (by omega) (by omega))⟩
  apply compare_strict_nonneg L 0 1 1 1 EB EA z w hzn hw hsum2 hB
  · intro i hi
    by_cases hi0 : i=0
    · subst i; exact hD0.ge
    by_cases hi1 : i=1
    · subst i
      have hpos : 0 < Real.sin g^2*v 2 := mul_pos (sq_pos_of_ne_zero hsg.ne') (hv 2 (by omega) hL)
      linarith
    by_cases hiend : i=L
    · subst i
      have hnonneg : 0 ≤ Real.sin g * Real.sin (g*L) * (v L-v (L-1)) :=
        mul_nonneg (mul_nonneg hsg.le (hs L (le_refl _))) (sub_nonneg.mpr (hmono L hL (le_refl _)))
      linarith
    · have hi2 : 2 ≤ i := by omega
      have hiL : i < L := by omega
      have h1 := hmono i hi2 hi
      have h2 := hmono (i+1) (by omega) (by omega)
      have h3 : v (i-1) ≤ v (i+1) := h1.trans (by simpa using h2)
      have hnonneg : 0 ≤ Real.sin g * Real.sin (g*i) * (v (i+1)-v (i-1)) :=
        mul_nonneg (mul_nonneg hsg.le (hs i hi)) (sub_nonneg.mpr h3)
      linarith [hDmid i hi2 hiL]
  · refine ⟨1,by omega,hz 1 (by omega) (by omega),?_⟩
    have hpos : 0 < Real.sin g^2*v 2 := mul_pos (sq_pos_of_ne_zero hsg.ne') (hv 2 (by omega) hL)
    linarith

end A2Comparison



end


/-! Verified development module: A2Perron -/
section

open Matrix BigOperators Finset
open scoped Matrix
namespace A2Perron

private def absVec {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i => |x i|)

lemma absVec_norm {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    ‖absVec x‖ = ‖x‖ := by
  have h : ‖absVec x‖^2 = ‖x‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2,absVec]
    simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg x,norm_nonneg (absVec x)]

lemma abs_quad_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : ∀ i j, i ≠ j → M i j ≤ 0) (x : n → ℝ) :
    (fun i => |x i|) ⬝ᵥ (M *ᵥ (fun i => |x i|)) ≤ x ⬝ᵥ (M *ᵥ x) := by
  simp only [Matrix.dot_mulVec_eq_sum_sum]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  by_cases hij : i=j
  · subst j
    have he : |x i| * |x i|=x i*x i := by rw [← sq, sq_abs,sq]
    have hh : |x i| * M i i * |x i| = x i * M i i * x i := by
      calc
        _ = M i i * (|x i| * |x i|) := by ring
        _ = M i i * (x i*x i) := by rw [he]
        _ = _ := by ring
    exact hh.le
  · have hh : x i * x j ≤ |x i| * |x j| := by
      rw [← abs_mul]; exact le_abs_self _
    have hmul := mul_le_mul_of_nonpos_left hh (hM _ _ hij)
    linarith

lemma real_quad {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (h : M.IsHermitian)
    (x : EuclideanSpace ℝ n) :
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).toSelfAdjoint.val.reApplyInnerSelf x =
      (fun i => x i) ⬝ᵥ (M *ᵥ (fun i => x i)) := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [LinearMap.IsSymmetric.toSelfAdjoint, RCLike.re_to_real]
  simp [dotProduct_comm]

theorem exists_nonneg_min_eigen {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (M : Matrix n n ℝ) (hM : M.IsHermitian) (hoff : ∀ i j, i ≠ j → M i j ≤ 0) :
    ∃ E : ℝ, ∃ x : n → ℝ, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧
      M *ᵥ x = E • x ∧
      ∀ μ : ℝ, ∀ y : n → ℝ, y ≠ 0 → M *ᵥ y = μ • y → E ≤ μ := by
  let T := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).toSelfAdjoint
  let F := T.val.reApplyInnerSelf
  have hproper := FiniteDimensional.proper_rclike ℝ (EuclideanSpace ℝ n)
  obtain ⟨z,hz⟩ : ∃ z : EuclideanSpace ℝ n, z ≠ 0 := exists_ne 0
  have hc : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ n) ‖z‖) := isCompact_sphere _ _
  have hn : (Metric.sphere (0 : EuclideanSpace ℝ n) ‖z‖).Nonempty := ⟨z,by simp⟩
  obtain ⟨x,hx,hxmin⟩ := hc.exists_isMinOn hn T.val.reApplyInnerSelf_continuous.continuousOn
  let y := absVec x
  have hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ n) ‖z‖ := by
    simpa [y,absVec_norm] using hx
  have hnorm : ‖y‖ = ‖z‖ := by simpa using hy
  have hyne : y ≠ 0 := by
    intro hzero
    rw [hzero,norm_zero] at hnorm
    exact hz (norm_eq_zero.mp hnorm.symm)
  have hF : F y ≤ F x := by
    dsimp [F,T,y]
    rw [real_quad M hM, real_quad M hM]
    exact abs_quad_le M hoff _
  have hymin : IsMinOn F (Metric.sphere (0 : EuclideanSpace ℝ n) ‖y‖) y := by
    intro w hw
    rw [hnorm] at hw
    exact hF.trans (hxmin hw)
  have heig := T.prop.hasEigenvector_of_isMinOn hyne hymin
  let E := ⨅ x : { x : EuclideanSpace ℝ n // x ≠ 0 }, T.val.rayleighQuotient x
  have hlin := heig.1
  rw [Module.End.mem_eigenspace_iff] at hlin
  have hvec : M *ᵥ (fun i => y i) = E • (fun i => y i) := by
    change M.toEuclideanLin y = E • y at hlin
    exact congrArg WithLp.ofLp hlin
  refine ⟨E,fun i => y i, ?_, fun i => abs_nonneg _,hvec,?_⟩
  · intro hzero
    apply hyne
    apply WithLp.ofLp_injective 2
    exact hzero
  · intro μ w hw he
    let w' := WithLp.toLp 2 w
    have hw' : w' ≠ 0 := by simpa [w'] using hw
    have hwl : T.val w' = μ • w' := by
      apply WithLp.ofLp_injective 2
      exact he
    have hR : T.val.rayleighQuotient w'=μ := by
      unfold ContinuousLinearMap.rayleighQuotient
      rw [ContinuousLinearMap.reApplyInnerSelf_apply,hwl]
      simp [inner_smul_left,inner_self_eq_norm_sq_to_K,hw',field]
    have hb : BddBelow (Set.range (fun x : {x : EuclideanSpace ℝ n // x ≠ 0} =>
        T.val.rayleighQuotient x.val)) := by
      refine ⟨-‖T.val‖,?_⟩
      rintro a ⟨v,rfl⟩
      have h := T.val.rayleighQuotient_le_norm v.val
      exact (abs_le.mp h).1
    rw [← hR]
    change (⨅ x : {x : EuclideanSpace ℝ n // x ≠ 0}, T.val.rayleighQuotient x.val) ≤ T.val.rayleighQuotient w'
    exact ciInf_le hb ⟨w',hw'⟩

lemma zero_neighbor {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (x : n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (E : ℝ) (he : M *ᵥ x = E • x) (i j : n) (hi : x i = 0)
    (hij : M i j < 0) : x j=0 := by
  have he' := congrFun he i
  change (∑ k, M i k*x k) = E*x i at he'
  rw [hi,mul_zero] at he'
  have hn : ∀ k ∈ (Finset.univ : Finset n), M i k*x k ≤ 0 := by
    intro k _
    by_cases h : i=k
    · subst k; rw [hi,mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hoff i k h) (hx k)
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hn).mp he' j (Finset.mem_univ j)
  exact (mul_eq_zero.mp hz).resolve_left hij.ne

theorem positive_path_eigen {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsHermitian)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hadj : ∀ k (hk : k + 1 < m), M ⟨k,by omega⟩ ⟨k+1,hk⟩ < 0) :
    ∃ E : ℝ, ∃ x : Fin m → ℝ, (∀ i, 0 < x i) ∧
      M *ᵥ x = E • x ∧
      ∀ μ : ℝ, ∀ y : Fin m → ℝ, y ≠ 0 → M *ᵥ y = μ • y → E ≤ μ := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨E,x,hne,hx,he,hmin⟩ := exists_nonneg_min_eigen M hM hoff
  refine ⟨E,x,?_,he,hmin⟩
  intro i
  by_contra! hi
  have h0 : x i=0 := le_antisymm hi (hx i)
  have hback : ∀ k, k ≤ i.val → ∀ hk : k < m, x ⟨k,hk⟩=0 := by
    intro k hk
    refine Nat.decreasingInduction' (P:=fun q => ∀ hq : q < m, x ⟨q,hq⟩=0)
      (fun j hji hkj hj => ?_) hk ?_
    · intro hjm
      have hs : j+1 < m := by omega
      have hj0 := hj hs
      have h' : M ⟨j+1,hs⟩ ⟨j,hjm⟩<0 := by
        have hh : M ⟨j+1,hs⟩ ⟨j,hjm⟩ = M ⟨j,hjm⟩ ⟨j+1,hs⟩ := by
          simpa using hM.apply ⟨j,hjm⟩ ⟨j+1,hs⟩
        rw [hh]
        exact hadj j hs
      exact zero_neighbor M hoff x hx E he _ _ hj0 h'
    · intro h
      exact h0
  have hzero : x ⟨0,hm⟩=0 := hback 0 (by omega) hm
  have hall : ∀ k (hk:k < m), x ⟨k,hk⟩=0 := by
    intro k
    induction k with
    | zero => intro hk; exact hzero
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      exact zero_neighbor M hoff x hx E he ⟨k,hk'⟩ ⟨k+1,hk⟩ (ih hk') (hadj k hk)
  apply hne
  funext j
  exact hall j.val j.isLt

end A2Perron
end


/-! Verified development module: A2Jacobi -/
section

open Matrix BigOperators Finset
open A2Comparison
namespace A2Jacobi

private noncomputable def jac (L : ℕ) (b u t e : ℝ) : Matrix (Fin (L+1)) (Fin (L+1)) ℝ :=
  fun i j =>
    (if i=j then (if i.val=1 then u else 0)+(if i.val=L then e else 0) else 0) -
    (if j.val+1=i.val then t*bond b j.val else 0) -
    (if i.val+1=j.val then t*bond b i.val else 0)

lemma jac_symmetric (L : ℕ) (b u t e : ℝ) : (jac L b u t e).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,jac]
  by_cases h : i=j
  · subst j; rfl
  · rw [if_neg h,if_neg (Ne.symm h)]
    ring

lemma jac_off (L : ℕ) {b u t e : ℝ} (hb : 0 < b) (ht : 0 < t) (i j : Fin (L+1)) (hij : i ≠ j) :
    jac L b u t e i j ≤ 0 := by
  unfold jac
  rw [if_neg hij]
  have h (k : ℕ) : 0 < bond b k := by unfold bond; split_ifs <;> positivity
  split_ifs <;> nlinarith [mul_pos ht (h i.val),mul_pos ht (h j.val)]

lemma jac_adj (L : ℕ) {b u t e : ℝ} (hb : 0 < b) (ht : 0 < t)
    (k : ℕ) (hk : k+1 < L+1) :
    jac L b u t e ⟨k,by omega⟩ ⟨k+1,hk⟩ < 0 := by
  unfold jac
  have hne : (⟨k,by omega⟩ : Fin (L+1)) ≠ ⟨k+1,hk⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  rw [if_neg hne]
  simp only [show ¬ k+1+1=k by omega,if_false,if_true,sub_zero,zero_sub]
  have hp : 0 < bond b k := by unfold bond; split_ifs <;> positivity
  exact neg_neg_of_pos (mul_pos ht hp)

private noncomputable def extend {L : ℕ} (v : Fin (L+1) → ℝ) (k : ℕ) : ℝ :=
  if hk : k < L+1 then v ⟨k,hk⟩ else 0

lemma extend_at {L : ℕ} (v : Fin (L+1) → ℝ) (i : Fin (L+1)) : extend v i.val=v i := by
  unfold extend
  rw [dif_pos i.isLt]

theorem jac_action (L : ℕ) (b u t e : ℝ) (v : Fin (L+1) → ℝ) (i : Fin (L+1)) :
    (jac L b u t e *ᵥ v) i = act L b u t e (extend v) i.val := by
  classical
  simp only [Matrix.mulVec,jac,dotProduct,sub_mul,Finset.sum_sub_distrib]
  have hdiag : ∑ j : Fin (L+1), (if i=j then
      (if i.val=1 then u else 0)+(if i.val=L then e else 0) else 0)*v j =
      ((if i.val=1 then u else 0)+(if i.val=L then e else 0))*v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj.symm]
    · simp
  have hprev : ∑ j : Fin (L+1), (if j.val+1=i.val then t*bond b j.val else 0)*v j =
      if i.val=0 then 0 else t*bond b (i.val-1)*extend v (i.val-1) := by
    by_cases h : i.val=0
    · rw [if_pos h]
      apply Finset.sum_eq_zero
      intro j _
      simp [h,show j.val+1≠0 by omega]
    · rw [if_neg h]
      let j₀ : Fin (L+1) := ⟨i.val-1,by have := i.isLt; omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hh : j₀.val+1=i.val := by dsimp [j₀]; omega
        rw [if_pos hh,show i.val-1=j₀.val by rfl,extend_at]
      · intro j _ hj
        have hne : j.val+1 ≠ i.val := by
          intro he
          apply hj
          apply Fin.ext
          dsimp [j₀]; omega
        simp [hne]
      · simp
  have hnext : ∑ j : Fin (L+1), (if i.val+1=j.val then t*bond b i.val else 0)*v j =
      if i.val=L then 0 else t*bond b i.val*extend v (i.val+1) := by
    by_cases h : i.val=L
    · rw [if_pos h]
      apply Finset.sum_eq_zero
      intro j _
      have hj := j.isLt
      simp [show i.val+1 ≠ j.val by omega]
    · rw [if_neg h]
      let j₀ : Fin (L+1) := ⟨i.val+1,by have := i.isLt; omega⟩
      rw [Finset.sum_eq_single j₀]
      · rw [if_pos rfl,show i.val+1=j₀.val by rfl,extend_at]
      · intro j _ hj
        have hne : i.val+1 ≠ j.val := by
          intro he
          apply hj
          exact Fin.ext he.symm
        simp [hne]
      · simp
  rw [hdiag,hprev,hnext]
  unfold act
  rw [extend_at]

theorem exists_positive_act_min (L : ℕ) {b u t e : ℝ} (hb : 0 < b) (ht : 0 < t) :
    ∃ E : ℝ, ∃ v : ℕ → ℝ,
      (∀ i ≤ L, 0 < v i) ∧
      (∀ i ≤ L, act L b u t e v i = E * v i) ∧
      ∀ μ : ℝ, ∀ y : Fin (L+1) → ℝ, y ≠ 0 →
        jac L b u t e *ᵥ y = μ • y → E ≤ μ := by
  obtain ⟨E,x,hx,he,hmin⟩ := A2Perron.positive_path_eigen
    (show 0 < L+1 by omega) (jac L b u t e) (jac_symmetric L b u t e)
    (jac_off L hb ht) (jac_adj L hb ht)
  refine ⟨E,extend x,?_,?_,hmin⟩
  · intro i hi
    have h : i < L+1 := by omega
    simpa [extend,h] using hx ⟨i,h⟩
  · intro i hi
    let j : Fin (L+1) := ⟨i,by omega⟩
    have hh := congrFun he j
    rw [jac_action] at hh
    simpa [j,extend,show i < L+1 by omega,Pi.smul_apply,smul_eq_mul] using hh

theorem zero_mode_not_min {L : ℕ} (hL : 2 ≤ L) {b u g : ℝ}
    (hb : 0 < b) (hu : 0 < u) (hu1 : u < 1) (hb2 : b*b=2*(1-u))
    (hg : 0 < g) (hgL : g*(2*(L:ℝ)+1)=Real.pi) :
    ∃ EA EB : ℝ, EA < EB ∧
      (∃ x : Fin (L+1) → ℝ, x ≠ 0 ∧
        jac L b u (Real.cos g) (-Real.cos g) *ᵥ x = EA • x) ∧
      (∀ μ : ℝ, ∀ y : Fin (L+1) → ℝ, y ≠ 0 →
        jac L b u 1 1 *ᵥ y = μ • y → EB ≤ μ) := by
  have hgsmall : g < Real.pi/2 := by
    have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
    have h := mul_le_mul_of_nonneg_left hL' hg.le
    nlinarith
  have ht : 0 < Real.cos g := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hgsmall⟩
  obtain ⟨EA,v,hv,hA,hminA⟩ := exists_positive_act_min L hb ht (u:=u) (e:= -Real.cos g)
  obtain ⟨EB,z,hz,hB,hminB⟩ := exists_positive_act_min L hb (by norm_num : (0:ℝ) < 1) (u:=u) (e:=1)
  have hc := two_magnon_compare hL hb hu hu1 hb2 hg hgL v z hv hz hA hB
  refine ⟨EA,EB,hc,⟨fun i=>v i.val,?_,?_⟩,hminB⟩
  · intro hzero
    have hh := congrFun hzero (0:Fin (L+1))
    have hp := hv 0 (by omega)
    simp at hh
    linarith
  · funext i
    rw [jac_action]
    have hext : ∀ k ≤ L, extend (fun i : Fin (L+1)=>v i.val) k=v k := by
      intro k hk; simp [extend,show k < L+1 by omega]
    -- compare the three coordinates used by act; all active indices are in range.
    unfold act
    rw [hext i.val (by have := i.isLt; omega)]
    rw [hext (i.val-1) (by have := i.isLt; omega)]
    by_cases hi : i.val=L
    · have hh := hA i.val (by have := i.isLt; omega)
      simp only [act,hi,if_true,sub_zero] at hh
      simpa only [hi,if_true,sub_zero,Pi.smul_apply,smul_eq_mul] using hh
    · rw [hext (i.val+1) (by have := i.isLt; omega)]
      exact hA i.val (by have := i.isLt; omega)

theorem other_mode_lower_bound {L : ℕ} (hL : 2 ≤ L) {b u p t e : ℝ}
    (hb : 0 < b) (hp : 0 < p) (hpt : p ≤ t) (he : -t ≤ e) (hs : p < t ∨ -t < e) :
    ∃ EA EB : ℝ, EA < EB ∧
      (∃ x : Fin (L+1) → ℝ, x ≠ 0 ∧ jac L b u t (-t) *ᵥ x = EA • x) ∧
      (∀ μ : ℝ, ∀ y : Fin (L+1) → ℝ, y ≠ 0 → jac L b u p e *ᵥ y = μ • y → EB ≤ μ) := by
  have ht : 0 < t := hp.trans_le hpt
  obtain ⟨EA,v,hv,hA,hminA⟩ := exists_positive_act_min L hb ht (u:=u) (e:=-t)
  obtain ⟨EB,z,hz,hB,hminB⟩ := exists_positive_act_min L hb hp (u:=u) (e:=e)
  have hc := compare_other_block hL hb hpt he hs v z hv hz hA hB
  refine ⟨EA,EB,hc,⟨fun i=>v i.val,?_,?_⟩,hminB⟩
  · intro hzero
    have hh := congrFun hzero (0:Fin (L+1))
    have hpos := hv 0 (by omega)
    simp at hh; linarith
  · funext i
    rw [jac_action]
    have hext : ∀ k ≤ L, extend (fun i : Fin (L+1)=>v i.val) k=v k := by
      intro k hk; simp [extend,show k < L+1 by omega]
    unfold act
    rw [hext i.val (by have := i.isLt; omega)]
    rw [hext (i.val-1) (by have := i.isLt; omega)]
    by_cases hi : i.val=L
    · have hh := hA i.val (by have := i.isLt; omega)
      simp only [act,hi,if_true,sub_zero] at hh
      simpa only [hi,if_true,sub_zero,Pi.smul_apply,smul_eq_mul] using hh
    · rw [hext (i.val+1) (by have := i.isLt; omega)]
      exact hA i.val (by have := i.isLt; omega)

theorem eigen_zero_first {L : ℕ} (hL : 2 ≤ L) {b u t e E : ℝ}
    (hb : b ≠ 0) (ht : t ≠ 0) (v : ℕ → ℝ)
    (he : ∀ i ≤ L, act L b u t e v i=E*v i) (hzero : v 0=0) :
    ∀ i ≤ L, v i=0 := by
  have h1 : v 1=0 := by
    have hh := he 0 (by omega)
    rw [act_zero hL,hzero,mul_zero] at hh
    rcases mul_eq_zero.mp hh with h|h
    · exact False.elim ((mul_ne_zero (neg_ne_zero.mpr ht) hb) h)
    · exact h
  have h2 : v 2=0 := by
    have hh := he 1 (by omega)
    rw [act_one hL,hzero,h1] at hh
    simp only [mul_zero,sub_zero,zero_sub,neg_eq_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left ht
  have hind : ∀ k, k+1≤L → v k=0 ∧ v (k+1)=0 := by
    intro k
    induction k with
    | zero => intro h; exact ⟨hzero,h1⟩
    | succ k ih =>
      intro hk
      have hk' : k+1 ≤ L := by omega
      obtain ⟨ha,hb'⟩ := ih hk'
      constructor
      · exact hb'
      · by_cases hh : k=0
        · subst k; exact h2
        · have hmid := he (k+1) hk'
          rw [act_mid (by omega) (by omega),Nat.add_sub_cancel,ha,hb'] at hmid
          simp only [mul_zero,zero_sub,sub_zero,neg_eq_zero,neg_mul] at hmid
          exact (mul_eq_zero.mp hmid).resolve_left ht
  intro i hi
  by_cases h : i=L
  · subst i
    have hh := (hind (L-1) (by omega)).2
    simpa [show L-1+1=L by omega] using hh
  · exact (hind i (by omega)).1

end A2Jacobi

end


/-! Verified development module: A2Hamiltonian -/
section

open Matrix BigOperators
open OMA.S_heisenberg_spin_rings_odd_k_rule
open OMA.R_heisenberg_spin_rings_odd_k_rule_R1
open A2Basis
namespace A2Ham

private abbrev Sites (L : ℕ) := Fin (2*L+1)
private abbrev PairIndex (L : ℕ) := Ring L × Fin (L+1)

lemma count_le_two {α : Type*} [DecidableEq α] (x y k : α) : countPair x y k ≤ 2 := by
  unfold countPair
  split_ifs <;> omega

private noncomputable def cfg {L d : ℕ} (hd : 3 ≤ d) (p : PairIndex L) :
    Sites L → Fin d := fun i =>
  ⟨configuration L p.1 p.2 (ZMod.finEquiv (2*L+1) i),by
    have h := count_le_two (leftSite L p.1 p.2) (rightSite L p.1 p.2) (ZMod.finEquiv (2*L+1) i)
    exact Nat.lt_of_le_of_lt h (by omega)⟩

lemma cfg_val {L d : ℕ} (hd : 3 ≤ d) (p : PairIndex L) (i : Sites L) :
    ((cfg hd p i):ℕ) = configuration L p.1 p.2 (ZMod.finEquiv (2*L+1) i) := rfl

theorem cfg_sum {L d : ℕ} (hd : 3 ≤ d) (p : PairIndex L) :
    ∑ i, ((cfg hd p i):ℕ) = 2 := by
  simp only [cfg_val]
  calc
    _ = ∑ k : Ring L, configuration L p.1 p.2 k :=
      Equiv.sum_comp (ZMod.finEquiv (2*L+1)).toEquiv (configuration L p.1 p.2)
    _ = 2 := sum_countPair _ _

theorem cfg_injective {L d : ℕ} (hd : 3 ≤ d) :
    Function.Injective (cfg (L:=L) hd) := by
  intro p q h
  apply configuration_injective L
  funext k
  let i := (ZMod.finEquiv (2*L+1)).symm k
  have hh := congrArg (fun σ : Sites L → Fin d => (σ i : ℕ)) h
  simp only [cfg_val,i,RingEquiv.apply_symm_apply] at hh
  exact hh

theorem cfg_sum_iff {L d : ℕ} (hd : 3 ≤ d) (σ : Sites L → Fin d) :
    (∑ i, (σ i : ℕ)) = 2 ↔ ∃ p, σ=cfg hd p := by
  constructor
  · intro h
    let f : Ring L → ℕ := fun k => (σ ((ZMod.finEquiv (2*L+1)).symm k) : ℕ)
    have hf : ∑ k, f k = 2 := by
      dsimp [f]
      calc
        _ = ∑ i : Sites L, (σ i : ℕ) :=
          Equiv.sum_comp (ZMod.finEquiv (2*L+1)).toEquiv.symm (fun i : Sites L => (σ i : ℕ))
        _ = 2 := h
    obtain ⟨p,hp⟩ := configuration_surjective L f hf
    refine ⟨p,?_⟩
    funext i
    apply Fin.ext
    rw [cfg_val,show (configuration L p.1 p.2) = f from hp]
    simp [f]
  · rintro ⟨p,rfl⟩
    exact cfg_sum hd p

private noncomputable def insertPair {L d : ℕ} (hd : 3 ≤ d) (v : PairIndex L → ℂ) :
    (Sites L → Fin d) → ℂ := fun σ => ∑ p, if σ = cfg hd p then v p else 0

lemma insertPair_at {L d : ℕ} (hd : 3 ≤ d) (v : PairIndex L → ℂ) (p : PairIndex L) :
    insertPair hd v (cfg hd p) = v p := by
  classical
  unfold insertPair
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [show cfg hd p ≠ cfg hd q from (cfg_injective hd).ne hq.symm]
  · simp

lemma insertPair_zero {L d : ℕ} (hd : 3 ≤ d) (v : PairIndex L → ℂ)
    (σ : Sites L → Fin d) (hσ : ¬∃ p, σ = cfg hd p) :
    insertPair hd v σ = 0 := by
  classical
  unfold insertPair
  apply Finset.sum_eq_zero
  intro p _
  exact if_neg (fun h => hσ ⟨p,h⟩)

lemma insertPair_mem {L d : ℕ} (hd : 3 ≤ d) (v : PairIndex L → ℂ) :
    insertPair hd v ∈ sector (2*L+1) d 2 := by
  rw [sector_iff]
  intro σ hσ
  apply insertPair_zero
  simpa only [← cfg_sum_iff hd] using hσ

lemma insertPair_surj {L d : ℕ} (hd : 3 ≤ d) (v : (Sites L → Fin d) → ℂ)
    (hv : v ∈ sector (2*L+1) d 2) : insertPair hd (fun p => v (cfg hd p)) = v := by
  funext σ
  by_cases hσ : ∃ p, σ = cfg hd p
  · obtain ⟨p,rfl⟩ := hσ
    simp [insertPair_at]
  · rw [insertPair_zero hd _ _ hσ]
    exact ((sector_iff v).mp hv σ (fun h => hσ ((cfg_sum_iff hd σ).mp h))).symm

private noncomputable def pairEquiv {L d : ℕ} (hd : 3 ≤ d) :
    (PairIndex L → ℂ) ≃ₗ[ℂ] sector (2*L+1) d 2 where
  toFun v := ⟨insertPair hd v,insertPair_mem hd v⟩
  invFun w p := w.val (cfg hd p)
  left_inv v := funext (insertPair_at hd v)
  right_inv w := Subtype.ext (insertPair_surj hd w.val w.property)
  map_add' v w := by
    apply Subtype.ext; funext σ
    change insertPair hd (v+w) σ = insertPair hd v σ + insertPair hd w σ
    simp only [insertPair, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _; split_ifs <;> simp
  map_smul' c v := by
    apply Subtype.ext; funext σ
    change insertPair hd (c • v) σ = c • insertPair hd v σ
    simp only [insertPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro p _; split_ifs <;> simp

lemma cfg_shift {L d : ℕ} (hd : 3 ≤ d) (p : PairIndex L) :
    cfg hd p ∘ (finRotate (2*L+1)).symm = cfg hd (p.1+1,p.2) := by
  funext i
  apply Fin.ext
  simp only [Function.comp_apply,cfg_val,configuration_shift]
  rw [finRotate_symm_apply,map_sub,map_one]

lemma site_shift_action {L d : ℕ} (hd : 3 ≤ d) (v : PairIndex L → ℂ) (p : PairIndex L) :
    ((shift (2*L+1) d).mulVec (insertPair hd v)) (cfg hd p) =
      v (p.1-1,p.2) := by
  rw [shift_action]
  have hc : cfg hd (p.1-1,p.2) ∘ (finRotate (2*L+1)).symm = cfg hd p := by
    rw [cfg_shift]; simp
  rw [← hc]
  have hh : (cfg hd (p.1-1,p.2) ∘ ⇑(finRotate (2*L+1)).symm) ∘ ⇑(finRotate (2*L+1)) =
      cfg hd (p.1-1,p.2) := by
    funext i; simp [Function.comp_apply]
  rw [hh,insertPair_at]

private abbrev HalfIndex (L : ℕ) := Ring L × Fin L

lemma distinct_half_sites (L : ℕ) (p : HalfIndex L) :
    leftSite L p.1 p.2.succ ≠ rightSite L p.1 p.2.succ := by
  intro h
  have hh := site_diff L p.1 p.2.succ
  rw [h,sub_self] at hh
  have hv := congrArg ZMod.val hh
  rw [ZMod.val_zero,ZMod.val_natCast_of_lt (by have := p.2.isLt; simp; omega)] at hv
  simp at hv

lemma configuration_half_le_one (L : ℕ) (p : HalfIndex L) (k : Ring L) :
    configuration L p.1 p.2.succ k ≤ 1 := by
  unfold configuration countPair
  have hne := distinct_half_sites L p
  split_ifs <;> simp_all

private noncomputable def cfgHalf {L : ℕ} (p : HalfIndex L) : Sites L → Fin 2 :=
  fun i => ⟨configuration L p.1 p.2.succ (ZMod.finEquiv (2*L+1) i),
    Nat.lt_of_le_of_lt (configuration_half_le_one L p _) (by decide)⟩

lemma cfgHalf_val {L : ℕ} (p : HalfIndex L) (i : Sites L) :
    (cfgHalf p i : ℕ) = configuration L p.1 p.2.succ (ZMod.finEquiv (2*L+1) i) := rfl

lemma cfgHalf_sum {L : ℕ} (p : HalfIndex L) :
    ∑ i, (cfgHalf p i : ℕ) = 2 := by
  simp only [cfgHalf_val]
  calc
    _ = ∑ k : Ring L, configuration L p.1 p.2.succ k :=
      Equiv.sum_comp (ZMod.finEquiv (2*L+1)).toEquiv (configuration L p.1 p.2.succ)
    _ = 2 := sum_countPair _ _

lemma cfgHalf_injective {L : ℕ} : Function.Injective (cfgHalf (L:=L)) := by
  intro p q h
  have hh : configuration L p.1 p.2.succ=configuration L q.1 q.2.succ := by
    funext k
    have he := congrArg (fun σ : Sites L → Fin 2 => (σ ((ZMod.finEquiv (2*L+1)).symm k):ℕ)) h
    simpa only [cfgHalf_val,RingEquiv.apply_symm_apply] using he
  have hp : (p.1,p.2.succ)=(q.1,q.2.succ) := configuration_injective L hh
  apply Prod.ext
  · exact congrArg (fun a : PairIndex L => a.1) hp
  · apply Fin.ext
    have he := congrArg (fun a : PairIndex L => a.2.val) hp
    simp at he
    omega

theorem cfgHalf_sum_iff {L : ℕ} (σ : Sites L → Fin 2) :
    (∑ i, (σ i : ℕ)) = 2 ↔ ∃ p, σ=cfgHalf p := by
  constructor
  · intro h
    let f : Ring L → ℕ := fun k => (σ ((ZMod.finEquiv (2*L+1)).symm k) : ℕ)
    have hf : ∑ k, f k = 2 := by
      dsimp [f]
      calc
        _ = ∑ i : Sites L, (σ i : ℕ) :=
          Equiv.sum_comp (ZMod.finEquiv (2*L+1)).toEquiv.symm (fun i : Sites L => (σ i : ℕ))
        _ = 2 := h
    obtain ⟨p,hp⟩ := configuration_surjective L f hf
    have hr : p.2.val ≠ 0 := by
      intro h0
      have hh := congrFun hp p.1
      have hcount : configuration L p.1 p.2 p.1=2 := by
        simp [configuration,countPair,leftSite,rightSite,h0]
      rw [hcount] at hh
      have hf2 : f p.1 < 2 := (σ ((ZMod.finEquiv (2*L+1)).symm p.1)).isLt
      omega
    let r : Fin L := ⟨p.2.val-1,by have := p.2.isLt; omega⟩
    have hre : r.succ=p.2 := by apply Fin.ext; dsimp [r]; omega
    refine ⟨(p.1,r),?_⟩
    funext i; apply Fin.ext
    rw [cfgHalf_val,show ((p.1,r):HalfIndex L).2.succ=p.2 from hre]
    change _=configuration L p.1 p.2 _
    rw [hp]; simp [f]
  · rintro ⟨p,rfl⟩
    exact cfgHalf_sum p

private noncomputable def insertHalf {L : ℕ} (v : HalfIndex L → ℂ) :
    (Sites L → Fin 2) → ℂ := fun σ => ∑ p, if σ = cfgHalf p then v p else 0

lemma insertHalf_at {L : ℕ} (v : HalfIndex L → ℂ) (p : HalfIndex L) :
    insertHalf v (cfgHalf p) = v p := by
  classical
  unfold insertHalf
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [show cfgHalf p ≠ cfgHalf q from cfgHalf_injective.ne hq.symm]
  · simp

lemma insertHalf_zero {L : ℕ} (v : HalfIndex L → ℂ)
    (σ : Sites L → Fin 2) (hσ : ¬∃ p, σ = cfgHalf p) :
    insertHalf v σ = 0 := by
  classical
  unfold insertHalf
  apply Finset.sum_eq_zero
  intro p _
  exact if_neg (fun h => hσ ⟨p,h⟩)

lemma insertHalf_mem {L : ℕ} (v : HalfIndex L → ℂ) :
    insertHalf v ∈ sector (2*L+1) 2 2 := by
  rw [sector_iff]
  intro σ hσ
  apply insertHalf_zero
  simpa only [← cfgHalf_sum_iff] using hσ

lemma insertHalf_surj {L : ℕ} (v : (Sites L → Fin 2) → ℂ)
    (hv : v ∈ sector (2*L+1) 2 2) : insertHalf (fun p => v (cfgHalf p)) = v := by
  funext σ
  by_cases hσ : ∃ p, σ = cfgHalf p
  · obtain ⟨p,rfl⟩ := hσ
    simp [insertHalf_at]
  · rw [insertHalf_zero _ _ hσ]
    exact ((sector_iff v).mp hv σ (fun h => hσ ((cfgHalf_sum_iff σ).mp h))).symm

private noncomputable def halfEquiv {L : ℕ} :
    (HalfIndex L → ℂ) ≃ₗ[ℂ] sector (2*L+1) 2 2 where
  toFun v := ⟨insertHalf v,insertHalf_mem v⟩
  invFun w p := w.val (cfgHalf p)
  left_inv v := funext (insertHalf_at v)
  right_inv w := Subtype.ext (insertHalf_surj w.val w.property)
  map_add' v w := by
    apply Subtype.ext; funext σ
    change insertHalf (v+w) σ = insertHalf v σ + insertHalf w σ
    simp only [insertHalf, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _; split_ifs <;> simp
  map_smul' c v := by
    apply Subtype.ext; funext σ
    change insertHalf (c • v) σ = c • insertHalf v σ
    simp only [insertHalf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _; split_ifs <;> simp

lemma cfgHalf_shift {L : ℕ} (p : HalfIndex L) :
    cfgHalf p ∘ (finRotate (2*L+1)).symm = cfgHalf (p.1+1,p.2) := by
  funext i; apply Fin.ext
  simp only [Function.comp_apply,cfgHalf_val,configuration_shift]
  rw [finRotate_symm_apply,map_sub,map_one]

theorem cfg_neighbor_sum {L d : ℕ} (hL : 2 ≤ L) (hd : 3 ≤ d) (p : PairIndex L) :
    ∑ i, ((cfg hd p i:ℕ)*(cfg hd p (finRotate (2*L+1) i):ℕ)) =
      if p.2.val=1 then 1 else 0 := by
  simp only [cfg_val]
  simp_rw [finRotate_apply,map_add,map_one]
  calc
    _ = ∑ k : Ring L, configuration L p.1 p.2 k * configuration L p.1 p.2 (k+1) :=
      Equiv.sum_comp (ZMod.finEquiv (2*L+1)).toEquiv
        (fun k => configuration L p.1 p.2 k * configuration L p.1 p.2 (k+1))
    _ = _ := neighbor_occupation L hL p

end A2Ham



end


/-! Verified development module: A2Hopping -/
section
open Matrix BigOperators
open OMA.S_heisenberg_spin_rings_odd_k_rule
open OMA.R_heisenberg_spin_rings_odd_k_rule_R1
namespace A2Hopping

private def CanHop {N d : ℕ} (σ : Fin N → Fin d) (i j : Fin N) : Prop :=
  0 < (σ i : ℕ) ∧ (σ j : ℕ)+1 < d

private def hop {N d : ℕ} (σ : Fin N → Fin d) (i j : Fin N) (h : CanHop σ i j) :
    Fin N → Fin d := fun k =>
  if k=i then ⟨(σ i : ℕ)-1, by have := (σ i).isLt; omega⟩
  else if k=j then ⟨(σ j : ℕ)+1,h.2⟩
  else σ k

lemma hop_from {N d : ℕ} (σ : Fin N → Fin d) (i j : Fin N) (h : CanHop σ i j) :
    (hop σ i j h i : ℕ) = (σ i : ℕ)-1 := by simp [hop]

lemma hop_to {N d : ℕ} (σ : Fin N → Fin d) (i j : Fin N) (hij : i ≠ j) (h : CanHop σ i j) :
    (hop σ i j h j : ℕ) = (σ j : ℕ)+1 := by simp [hop,hij.symm]

lemma hop_other {N d : ℕ} (σ : Fin N → Fin d) (i j k : Fin N) (h : CanHop σ i j)
    (hi : k ≠ i) (hj : k ≠ j) : hop σ i j h k = σ k := by simp [hop,hi,hj]

private noncomputable def coeff {N d : ℕ} (σ : Fin N → Fin d) (i j : Fin N) : ℂ :=
  (Real.sqrt ((σ i : ℕ) * ((d : ℝ)-(σ i : ℕ))) : ℂ)
  * (Real.sqrt (((σ j : ℕ)+1) * ((d : ℝ)-((σ j : ℕ)+1))) : ℂ)

lemma sm_rev {d : ℕ} (a b : Fin d) : sm d a b = sp d b a := by
  simp only [sm,Matrix.conjTranspose_apply,sp,Matrix.of_apply]
  split_ifs <;> simp

private noncomputable def entry {N d : ℕ} (σ τ : Fin N → Fin d) (i j : Fin N) : ℂ :=
  if ∀ k, k ≠ i → k ≠ j → σ k=τ k then
    sm d (σ i) (τ i) * sp d (σ j) (τ j) else 0

theorem entry_hop {N d : ℕ} (σ : Fin N → Fin d) (i j : Fin N) (hij : i ≠ j)
    (h : CanHop σ i j) :
    entry σ (hop σ i j h) i j = coeff σ i j := by
  unfold entry
  rw [if_pos (fun k hi hj => (hop_other σ i j k h hi hj).symm),sm_rev]
  unfold sp coeff
  simp only [Matrix.of_apply,hop_from,hop_to σ i j hij]
  have h1 : (σ i : ℕ) = (σ i : ℕ)-1+1 := by have := h.1; omega
  rw [if_pos h1]
  simp only [if_true]
  push_cast
  rfl

lemma entry_zero_of_ne {N d : ℕ} (σ τ : Fin N → Fin d) (i j : Fin N) (hij : i ≠ j)
    (h : CanHop σ i j) (hne : τ ≠ hop σ i j h) : entry σ τ i j=0 := by
  classical
  unfold entry
  by_cases hout : ∀ k, k ≠ i → k ≠ j → σ k=τ k
  · rw [if_pos hout,sm_rev]
    unfold sp
    simp only [Matrix.of_apply]
    by_cases hi : (σ i : ℕ)=(τ i : ℕ)+1
    · by_cases hj : (τ j : ℕ)=(σ j : ℕ)+1
      · exfalso
        apply hne
        funext k
        by_cases hk : k=i
        · subst k
          apply Fin.ext
          rw [hop_from]
          omega
        by_cases hk' : k=j
        · subst k
          apply Fin.ext
          rw [hop_to σ i j hij]
          exact hj
        · rw [hop_other σ i j k h hk hk']
          exact (hout k hk hk').symm
      · simp [hj]
    · simp [hi]
  · simp [hout]

lemma entry_zero_invalid {N d : ℕ} (σ τ : Fin N → Fin d) (i j : Fin N)
    (h : ¬CanHop σ i j) : entry σ τ i j=0 := by
  classical
  unfold entry
  by_cases hout : ∀ k, k ≠ i → k ≠ j → σ k=τ k
  · rw [if_pos hout,sm_rev]
    unfold sp
    simp only [Matrix.of_apply]
    by_cases hi : (σ i : ℕ)=(τ i : ℕ)+1
    · by_cases hj : (τ j : ℕ)=(σ j : ℕ)+1
      · exfalso
        apply h
        unfold CanHop
        have ht := (τ j).isLt
        omega
      · simp [hj]
    · simp [hi]
  · simp [hout]

private noncomputable def hopTerm {N d : ℕ} (σ : Fin N → Fin d) (i j : Fin N)
    (v : (Fin N → Fin d) → ℂ) : ℂ := by
  classical
  exact if h : CanHop σ i j then coeff σ i j * v (hop σ i j h) else 0

theorem sum_entry {N d : ℕ} (σ : Fin N → Fin d) (i j : Fin N) (hij : i ≠ j)
    (v : (Fin N → Fin d) → ℂ) :
    ∑ τ, entry σ τ i j * v τ = hopTerm σ i j v := by
  classical
  unfold hopTerm
  by_cases h : CanHop σ i j
  · rw [dif_pos h,Finset.sum_eq_single (hop σ i j h)]
    · rw [entry_hop σ i j hij h]
    · intro τ _ hne
      rw [entry_zero_of_ne σ τ i j hij h hne,zero_mul]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro τ _
    rw [entry_zero_invalid σ τ i j h,zero_mul]

theorem exchange_action {N d : ℕ} (σ : Fin N → Fin d) (i j : Fin N) (hij : i ≠ j)
    (v : (Fin N → Fin d) → ℂ) :
    (exchange d i j).mulVec v σ =
      (((d:ℂ)-1)/2-(σ i:ℕ))*(((d:ℂ)-1)/2-(σ j:ℕ))*v σ +
       (2:ℂ)⁻¹*(hopTerm σ i j v+hopTerm σ j i v) := by
  classical
  simp only [Matrix.mulVec,dotProduct,exchange_apply i j hij]
  have he (τ : Fin N → Fin d) :
      (if ∀ k, k ≠ i → k ≠ j → σ k = τ k then
        (2 : ℂ)⁻¹ * (sp d (σ i) (τ i) * sm d (σ j) (τ j) +
                    sm d (σ i) (τ i) * sp d (σ j) (τ j)) else 0) =
       (2:ℂ)⁻¹*(entry σ τ i j+entry σ τ j i) := by
    unfold entry
    have heq : (∀ k, k ≠ i → k ≠ j → σ k=τ k) ↔ (∀ k, k ≠ j → k ≠ i → σ k=τ k) :=
      ⟨fun h k hj hi => h k hi hj,fun h k hi hj => h k hj hi⟩
    by_cases h : ∀ k, k ≠ i → k ≠ j → σ k=τ k
    · simp only [if_pos h,if_pos (heq.mp h)]
      ring
    · have hn : ¬∀ k, k ≠ j → k ≠ i → σ k = τ k := fun hh => h (heq.mpr hh)
      rw [if_neg h,if_neg h,if_neg hn,add_zero,mul_zero]
  simp only [he,add_mul,Finset.sum_add_distrib]
  have hd : ∑ τ, (if σ = τ then (((d:ℂ)-1)/2-(σ i:ℕ))*(((d:ℂ)-1)/2-(σ j:ℕ)) else 0) * v τ =
      (((d:ℂ)-1)/2-(σ i:ℕ))*(((d:ℂ)-1)/2-(σ j:ℕ))*v σ := by
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hτ; simp [Ne.symm hτ]
    · simp
  rw [hd]
  simp_rw [mul_assoc,add_mul]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,sum_entry σ i j hij,sum_entry σ j i hij.symm]

/-- The diagonal energy of every two-excitation configuration, before applying the geometric
    adjacency classification. -/
theorem diagonal_two {N d : ℕ} (σ : Fin N → Fin d) (hs : ∑ i, (σ i : ℕ)=2) :
    (∑ i, (((d:ℂ)-1)/2-(σ i:ℕ))*(((d:ℂ)-1)/2-(σ (finRotate N i):ℕ))) =
    (N:ℂ)*(((d:ℂ)-1)/2)^2-4*(((d:ℂ)-1)/2) +
    ∑ i, (σ i : ℕ)*(σ (finRotate N i):ℕ) := by
  let s : ℂ := ((d:ℂ)-1)/2
  have hsc : ∑ i, ((σ i : ℕ):ℂ)=2 := by exact_mod_cast hs
  have hsr : ∑ i, ((σ (finRotate N i) : ℕ):ℂ)=2 :=
    (Equiv.sum_comp (finRotate N) (fun i => ((σ i : ℕ):ℂ))).trans hsc
  have ht (i : Fin N) :
      (s-((σ i:ℕ):ℂ))*(s-((σ (finRotate N i):ℕ):ℂ)) =
      s^2 - s*(σ i:ℕ) - s*(σ (finRotate N i):ℕ) +
        (σ i:ℕ)*(σ (finRotate N i):ℕ) := by ring
  change (∑ i, (s-(σ i:ℕ))*(s-(σ (finRotate N i):ℕ))) = _ 
  simp_rw [ht,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [hsc,hsr]
  simp [s]
  ring

theorem hamiltonian_action {N d : ℕ} (hN : 2 ≤ N) (σ : Fin N → Fin d)
    (v : (Fin N → Fin d) → ℂ) (hs : ∑ i, (σ i : ℕ)=2) :
    (hamiltonian N d).mulVec v σ =
     ((N:ℂ)*(((d:ℂ)-1)/2)^2-4*(((d:ℂ)-1)/2)+∑ i, (σ i:ℕ)*(σ (finRotate N i):ℕ))*v σ +
     (2:ℂ)⁻¹*∑ i, (hopTerm σ i (finRotate N i) v+hopTerm σ (finRotate N i) i v) := by
  classical
  have hnf (i : Fin N) : i ≠ finRotate N i := by
    intro h
    haveI : NeZero N := ⟨by omega⟩
    rw [finRotate_apply] at h
    have h1 : (1 : Fin N) = 0 := by
      exact add_left_cancel (h.symm.trans (add_zero i).symm)
    have hval := congrArg Fin.val h1
    simp [Fin.val_one,show 1 < N by omega] at hval
    omega
  unfold hamiltonian
  rw [Matrix.sum_mulVec]
  simp only [Finset.sum_apply,exchange_action σ _ _ (hnf _) v,
    Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,diagonal_two σ hs]

end A2Hopping

end


/-! Verified development module: A2Bridge -/
section

open Matrix BigOperators
open A2Basis A2Ham A2Hopping
open OMA.S_heisenberg_spin_rings_odd_k_rule
namespace A2Bridge

private noncomputable def pairOccupation {L d : ℕ} (hd : 3 ≤ d) (x y : Ring L) : Sites L → Fin d :=
  fun i => ⟨countPair x y (ZMod.finEquiv (2*L+1) i),
    Nat.lt_of_le_of_lt (count_le_two _ _ _) (by omega)⟩

lemma pairOccupation_val {L d : ℕ} (hd : 3 ≤ d) (x y : Ring L) (i : Sites L) :
    ((pairOccupation hd x y i):ℕ) = countPair x y (ZMod.finEquiv (2*L+1) i) := rfl

theorem pairOccupation_cfg {L d : ℕ} (hd : 3 ≤ d) (p : PairIndex L) :
    pairOccupation hd (leftSite L p.1 p.2) (rightSite L p.1 p.2) = cfg hd p := rfl

lemma pairOccupation_congr {L d : ℕ} (hd : 3 ≤ d) (x y x' y' : Ring L)
    (h : countPair x y=countPair x' y') : pairOccupation hd x y=pairOccupation hd x' y' := by
  funext i
  apply Fin.ext
  simp only [pairOccupation_val]
  rw [h]

lemma pairOccupation_comm {L d : ℕ} (hd : 3 ≤ d) (x y : Ring L) :
    pairOccupation hd x y=pairOccupation hd y x := pairOccupation_congr hd _ _ _ _ (countPair_comm x y)

lemma canHop_pair {L d : ℕ} (hd : 3 ≤ d) (x y z : Ring L) (hxz : x ≠ z) :
    CanHop (pairOccupation hd x y) ((ZMod.finEquiv (2*L+1)).symm x)
      ((ZMod.finEquiv (2*L+1)).symm z) := by
  unfold CanHop
  simp only [pairOccupation_val,RingEquiv.apply_symm_apply]
  constructor
  · exact (countPair_positive_iff x y x).mpr (Or.inl rfl)
  · have h := (donor_acceptor_bound x y z hxz).2
    omega

lemma hop_pair {L d : ℕ} (hd : 3 ≤ d) (x y z : Ring L) (hxz : x ≠ z) :
    hop (pairOccupation hd x y) ((ZMod.finEquiv (2*L+1)).symm x)
      ((ZMod.finEquiv (2*L+1)).symm z) (canHop_pair hd x y z hxz) =
      pairOccupation hd z y := by
  funext k
  apply Fin.ext
  let e := ZMod.finEquiv (2*L+1)
  have hh := congrFun (moveCount_pair x y z hxz) (e k)
  by_cases hk : k=e.symm x
  · subst k
    rw [hop_from,pairOccupation_val,pairOccupation_val]
    simp only [RingEquiv.apply_symm_apply]
    simpa [e,moveCount] using hh
  by_cases hz : k=e.symm z
  · subst k
    have hne : e.symm x ≠ e.symm z := e.symm.injective.ne hxz
    rw [hop_to _ _ _ hne,pairOccupation_val,pairOccupation_val]
    simpa [e,moveCount,hxz.symm] using hh
  · have hhx : e k ≠ x := fun h => hk (e.eq_symm_apply.mpr h)
    have hhz : e k ≠ z := fun h => hz (e.eq_symm_apply.mpr h)
    rw [hop_other _ _ _ _ _ hk hz,pairOccupation_val,pairOccupation_val]
    simpa [e,moveCount,hhx,hhz] using hh

lemma hopTerm_pair {L d : ℕ} (hd : 3 ≤ d) (x y z : Ring L) (hxz : x ≠ z)
    (v : (Sites L → Fin d) → ℂ) :
    hopTerm (pairOccupation hd x y) ((ZMod.finEquiv (2*L+1)).symm x)
      ((ZMod.finEquiv (2*L+1)).symm z) v =
      coeff (pairOccupation hd x y) ((ZMod.finEquiv (2*L+1)).symm x)
      ((ZMod.finEquiv (2*L+1)).symm z) * v (pairOccupation hd z y) := by
  unfold hopTerm
  rw [dif_pos (canHop_pair hd x y z hxz),hop_pair hd x y z hxz]

lemma hopTerm_nonpair_zero {L d : ℕ} (hd : 3 ≤ d) (x y : Ring L) (i j : Sites L)
    (hx : ZMod.finEquiv (2*L+1) i ≠ x) (hy : ZMod.finEquiv (2*L+1) i ≠ y)
    (v : (Sites L → Fin d) → ℂ) :
    hopTerm (pairOccupation hd x y) i j v = 0 := by
  unfold hopTerm
  rw [dif_neg]
  unfold CanHop
  simp [pairOccupation_val,countPair,hx,hy]

/-- Raw off-diagonal coefficient, prior to multiplying by the 1/2 in exchange. -/
private noncomputable def enhanced (d : ℕ) : ℂ :=
  (Real.sqrt (2*((d:ℝ)-2)) : ℂ)*(Real.sqrt ((d:ℝ)-1) : ℂ)

theorem pair_coeff {L d : ℕ} (hd : 3 ≤ d) (x y z : Ring L) (hxz : x ≠ z) :
    coeff (pairOccupation hd x y) ((ZMod.finEquiv (2*L+1)).symm x)
      ((ZMod.finEquiv (2*L+1)).symm z) =
    if x=y ∨ z=y then enhanced d else ((d:ℂ)-1) := by
  unfold coeff
  simp only [pairOccupation_val,RingEquiv.apply_symm_apply,countPair,if_pos rfl,if_neg hxz.symm,zero_add]
  by_cases hxy : x=y
  · subst y
    simp [hxz.symm,enhanced]
  by_cases hzy : z=y
  · subst y
    simp [hxz,enhanced]
    ring
  · simp [hxy,hzy]
    have hd' : 0 ≤ (d:ℝ)-1 := by
      have h : (3:ℝ)≤d := by exact_mod_cast hd
      linarith
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt hd']
    push_cast
    ring


lemma sum_hops {L d : ℕ} (hd : 3 ≤ d) (x y : Ring L)
    (next : Ring L → Ring L) (hn : ∀ k, k ≠ next k)
    (v : (Sites L → Fin d) → ℂ) :
    (∑ k : Ring L, hopTerm (pairOccupation hd x y)
      ((ZMod.finEquiv (2*L+1)).symm k) ((ZMod.finEquiv (2*L+1)).symm (next k)) v) =
      (if x=y ∨ next x=y then enhanced d else ((d:ℂ)-1))*v (pairOccupation hd (next x) y)
      + (if x=y then 0 else
        (if next y=x then enhanced d else ((d:ℂ)-1))*v (pairOccupation hd x (next y))) := by
  classical
  let e := ZMod.finEquiv (2*L+1)
  let f := fun k : Ring L => hopTerm (pairOccupation hd x y) (e.symm k) (e.symm (next k)) v
  have hz (k : Ring L) (hx : k ≠ x) (hy : k ≠ y) : f k=0 := by
    apply hopTerm_nonpair_zero hd x y
    · simpa [e] using hx
    · simpa [e] using hy
  have hx : f x = (if x=y ∨ next x=y then enhanced d else ((d:ℂ)-1))*v (pairOccupation hd (next x) y) := by
    dsimp [f,e]
    rw [hopTerm_pair hd x y (next x) (hn x),pair_coeff hd x y (next x) (hn x)]
  by_cases hxy : x=y
  · change ∑ k, f k = _
    rw [Finset.sum_eq_single x, hx, if_pos hxy, add_zero]
    · intro k _ hk
      exact hz k hk (by simpa [← hxy] using hk)
    · simp
  · have hy : f y = (if next y=x then enhanced d else ((d:ℂ)-1))*v (pairOccupation hd x (next y)) := by
      dsimp [f,e]
      rw [pairOccupation_comm hd x y,hopTerm_pair hd y x (next y) (hn y),pair_coeff hd y x (next y) (hn y),pairOccupation_comm hd (next y) x]
      simp [Ne.symm hxy]
    change ∑ k, f k = _
    rw [if_neg hxy,← hx,← hy]
    have hsum : (∑ k ∈ ({x,y}:Finset (Ring L)), f k) = ∑ k, f k := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
      exact hz k hk.1 hk.2
    rw [← hsum, Finset.sum_insert (by simpa using hxy),Finset.sum_singleton]

end A2Bridge
end


/-! Verified development module: A2FourierBlock -/
section

open BigOperators ZMod
open A2Basis
namespace A2FourierBlock

private noncomputable def weight (s : ℝ) (r : ℕ) : ℝ :=
  if r=0 then Real.sqrt (s*(2*s-1)) else s

/-- The pair-motion operator in center/separation coordinates, after subtracting Ns²−4s.
    The concrete site Hamiltonian must still be identified with this operator. -/
private noncomputable def pairAction (L : ℕ) (s : ℝ) (f : Ring L → ℕ → ℂ)
    (c : Ring L) (r : ℕ) : ℂ :=
  (if r=1 then f c r else 0) +
  (if r=0 then 0 else (weight s (r-1):ℂ)*(f (c+half L) (r-1)+f (c-half L) (r-1))) +
  (if r=L then (s:ℂ)*(f (c+half L) r+f (c-half L) r)
    else (weight s r:ℂ)*(f (c+half L) (r+1)+f (c-half L) (r+1)))

private noncomputable def cval (L : ℕ) (k : Ring L) : ℝ :=
  Real.cos (2*Real.pi*((half L*k).val:ℝ)/(2*L+1:ℕ))

private noncomputable def mode (L : ℕ) (k : Ring L) (v : ℕ → ℂ) (c : Ring L) (r : ℕ) : ℂ :=
  stdAddChar (c*k)*v r

private noncomputable def rawBlock (L : ℕ) (s c : ℝ) (v : ℕ → ℂ) (r : ℕ) : ℂ :=
  (if r=1 then v r else 0) +
  (if r=0 then 0 else (2*c*weight s (r-1):ℝ)*v (r-1)) +
  (if r=L then (2*c*s:ℝ)*v r else (2*c*weight s r:ℝ)*v (r+1))

lemma mode_neighbors (L : ℕ) (k : Ring L) (v : ℕ → ℂ) (c : Ring L) (r : ℕ) :
    mode L k v (c+half L) r + mode L k v (c-half L) r =
      stdAddChar (c*k)*((2*cval L k:ℝ)*v r) := by
  unfold mode
  rw [add_mul,sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
  have hchar := SpinFourier.char_sum (half L*k)
  unfold cval
  -- character sum is unchanged by exchanging the two terms
  have he : stdAddChar (half L*k) + stdAddChar (-(half L*k)) =
      (2*Real.cos (2*Real.pi*((half L*k).val:ℝ)/(2*L+1:ℕ)):ℝ) := by
    rw [add_comm]; exact hchar
  calc
    _ = stdAddChar (c*k)*((stdAddChar (half L*k)+stdAddChar (-(half L*k)))*v r) := by ring
    _ = _ := by rw [he]

theorem pair_fourier (L : ℕ) (s : ℝ) (k : Ring L) (v : ℕ → ℂ)
    (c : Ring L) (r : ℕ) :
    pairAction L s (mode L k v) c r =
      stdAddChar (c*k)*rawBlock L s (cval L k) v r := by
  unfold pairAction rawBlock
  rw [mode_neighbors,mode_neighbors,mode_neighbors]
  simp only [mode]
  split_ifs <;> push_cast <;> ring

lemma weight_scale (s : ℝ) (hs : 1 ≤ s) (r : ℕ) :
    weight s r = s*A2Comparison.bond (Real.sqrt (2*(1-1/(2*s)))) r := by
  unfold weight A2Comparison.bond
  by_cases h : r=0
  · simp only [h,if_true]
    have hs0 : 0 < s := by linarith
    have hpos : 0 ≤ 2*(1-1/(2*s)) := by
      apply mul_nonneg (by norm_num)
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      linarith
    have hpos2 : 0 ≤ s*(2*s-1) := mul_nonneg hs0.le (by linarith)
    have heq : s^2*(2*(1-1/(2*s))) = s*(2*s-1) := by
      field_simp <;> ring
    have hsq : (Real.sqrt (s*(2*s-1)))^2 = (s*Real.sqrt (2*(1-1/(2*s))))^2 := by
      rw [Real.sq_sqrt hpos2,mul_pow,Real.sq_sqrt hpos,heq]
    nlinarith [Real.sqrt_nonneg (s*(2*s-1)),mul_nonneg hs0.le (Real.sqrt_nonneg (2*(1-1/(2*s))))]
  · simp [h]

lemma real_block_scaled (L : ℕ) (s c : ℝ) (hs : 1 ≤ s) (v : ℕ → ℝ) (r : ℕ) :
    rawBlock L s c (fun j => (v j:ℂ)) r =
      ((2*s * A2Comparison.act L (Real.sqrt (2*(1-1/(2*s)))) (1/(2*s)) (-c) c v r : ℝ):ℂ) := by
  unfold rawBlock A2Comparison.act
  simp_rw [weight_scale s hs]
  have hn : s ≠ 0 := by linarith
  have hnC : (s:ℂ) ≠ 0 := by exact_mod_cast hn
  split_ifs <;> push_cast <;> field_simp [hn,hnC] <;> ring

end A2FourierBlock
end


/-! Verified development module: A2Action -/
section

open Matrix BigOperators
open OMA.S_heisenberg_spin_rings_odd_k_rule
open A2Basis A2Ham A2Hopping A2Bridge A2FourierBlock
namespace A2Action

lemma ring_one_ne_zero (L : ℕ) (hL : 2≤L) : (1:Ring L)≠0 := by
  intro h
  have hh := congrArg ZMod.val h
  have hv : (1:Ring L).val=1 := ZMod.val_natCast_of_lt (by omega : 1 < 2*L+1)
  rw [hv,ZMod.val_zero] at hh
  omega

lemma ring_plus_ne (L : ℕ) (hL : 2≤L) (k : Ring L) : k≠k+1 := by
  intro h; apply ring_one_ne_zero L hL
  exact add_left_cancel (h.symm.trans (add_zero k).symm)

lemma ring_minus_ne (L : ℕ) (hL : 2≤L) (k : Ring L) : k≠k-1 := by
  intro h
  apply ring_one_ne_zero L hL
  linear_combination h

lemma pair_sum {L d : ℕ} (hd : 3≤d) (x y : Ring L) :
    ∑ i, ((pairOccupation hd x y i):ℕ)=2 := by
  simp only [pairOccupation_val]
  rw [show (∑ i : Sites L, countPair x y (ZMod.finEquiv (2*L+1) i)) = ∑ k : Ring L, countPair x y k from
    Equiv.sum_comp (ZMod.finEquiv (2*L+1)).toEquiv (countPair x y)]
  exact sum_countPair _ _

private noncomputable def hopPair {L d : ℕ} (hd : 3≤d) (x y z : Ring L)
    (v : (Sites L → Fin d) → ℂ) : ℂ :=
  (if x=y ∨ z=y then enhanced d else ((d:ℂ)-1))*v (pairOccupation hd z y)

lemma forward_sum {L d : ℕ} (hL : 2≤L) (hd : 3≤d) (x y : Ring L)
    (v : (Sites L → Fin d) → ℂ) :
    (∑ i, hopTerm (pairOccupation hd x y) i (finRotate (2*L+1) i) v) =
    hopPair hd x y (x+1) v + (if x=y then 0 else hopPair hd y x (y+1) v) := by
  let e := ZMod.finEquiv (2*L+1)
  have hnext (i : Sites L) : e (finRotate (2*L+1) i)=e i+1 := by
    simp [e,finRotate_apply,map_add]
  have hre : (∑ i, hopTerm (pairOccupation hd x y) i (finRotate (2*L+1) i) v) =
      ∑ k : Ring L, hopTerm (pairOccupation hd x y) (e.symm k) (e.symm (k+1)) v := by
    rw [← Equiv.sum_comp e.toEquiv]
    apply Finset.sum_congr rfl
    intro i _
    change _ = hopTerm _ (e.symm (e i)) (e.symm (e i+1)) v
    rw [← hnext,RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply]
  rw [hre,sum_hops hd x y (fun k=>k+1) (ring_plus_ne L hL)]
  unfold hopPair
  by_cases hxy : x=y
  · simp [hxy]
  · simp [hxy,Ne.symm hxy,pairOccupation_comm hd (y+1) x]

lemma backward_sum {L d : ℕ} (hL : 2≤L) (hd : 3≤d) (x y : Ring L)
    (v : (Sites L → Fin d) → ℂ) :
    (∑ i, hopTerm (pairOccupation hd x y) (finRotate (2*L+1) i) i v) =
    hopPair hd x y (x-1) v + (if x=y then 0 else hopPair hd y x (y-1) v) := by
  let e := ZMod.finEquiv (2*L+1)
  let rot := finRotate (2*L+1)
  have hprev (i : Sites L) : e (rot.symm i)=e i-1 := by
    simp [e,rot,finRotate_symm_apply,map_sub]
  have hfirst : (∑ i, hopTerm (pairOccupation hd x y) (rot i) i v) =
      ∑ i, hopTerm (pairOccupation hd x y) i (rot.symm i) v := by
    rw [← Equiv.sum_comp rot.symm]
    simp
  have hre : (∑ i, hopTerm (pairOccupation hd x y) i (rot.symm i) v) =
      ∑ k : Ring L, hopTerm (pairOccupation hd x y) (e.symm k) (e.symm (k-1)) v := by
    rw [← Equiv.sum_comp e.toEquiv]
    apply Finset.sum_congr rfl
    intro i _
    change _ = hopTerm _ (e.symm (e i)) (e.symm (e i-1)) v
    rw [← hprev,RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply]
  change ∑ i, hopTerm (pairOccupation hd x y) (rot i) i v = _
  rw [hfirst,hre,sum_hops hd x y (fun k=>k-1) (ring_minus_ne L hL)]
  unfold hopPair
  by_cases hxy : x=y
  · simp [hxy]
  · simp [hxy,Ne.symm hxy,pairOccupation_comm hd (y-1) x]

theorem site_row {L d : ℕ} (hL : 2≤L) (hd : 3≤d) (p : PairIndex L)
    (v : (Sites L → Fin d) → ℂ) :
    let x := leftSite L p.1 p.2
    let y := rightSite L p.1 p.2
    (hamiltonian (2*L+1) d).mulVec v (cfg hd p) =
    (((2*L+1:ℕ):ℂ)*(((d:ℂ)-1)/2)^2-4*(((d:ℂ)-1)/2)+(if p.2.val=1 then 1 else 0))*v (cfg hd p) +
    (2:ℂ)⁻¹ * (hopPair hd x y (x+1) v + (if x=y then 0 else hopPair hd y x (y+1) v)
      + (hopPair hd x y (x-1) v + (if x=y then 0 else hopPair hd y x (y-1) v))) := by
  dsimp only
  rw [hamiltonian_action (by omega) _ v (cfg_sum hd p),cfg_neighbor_sum hL hd p]
  push_cast
  simp only [Finset.sum_add_distrib]
  rw [← pairOccupation_cfg hd p,forward_sum hL hd,backward_sum hL hd]

end A2Action
end


/-! Verified development module: A2Motion -/
section

open Matrix BigOperators
open OMA.S_heisenberg_spin_rings_odd_k_rule
open A2Basis A2Ham A2Bridge A2Action A2FourierBlock
namespace A2Motion

lemma r_cast_val (L : ℕ) (r : Fin (L+1)) :
    ((r.val:Ring L)).val=r.val := ZMod.val_natCast_of_lt (by have := r.isLt; omega)

lemma left_eq_right_iff (L : ℕ) (c : Ring L) (r : Fin (L+1)) :
    leftSite L c r=rightSite L c r ↔ r.val=0 := by
  constructor
  · intro h
    have hh := site_diff L c r
    rw [← h,sub_self] at hh
    have hv := congrArg ZMod.val hh
    rw [r_cast_val,ZMod.val_zero] at hv
    exact hv.symm
  · intro h
    simp [leftSite,rightSite,h]

lemma left_in_iff (L : ℕ) (hL : 2≤L) (c : Ring L) (r : Fin (L+1)) :
    leftSite L c r+1=rightSite L c r ↔ r.val=1 := by
  have hd := site_diff L c r
  constructor
  · intro h
    have he : (1:Ring L)=(r.val:Ring L) := by linear_combination hd + h
    have hv := congrArg ZMod.val he
    rw [r_cast_val,show (1:Ring L).val=1 by exact ZMod.val_natCast_of_lt (by omega : 1 < 2*L+1)] at hv
    exact hv.symm
  · intro h
    rw [h,Nat.cast_one] at hd
    linear_combination -hd

lemma right_in_iff (L : ℕ) (hL : 2≤L) (c : Ring L) (r : Fin (L+1)) :
    rightSite L c r-1=leftSite L c r ↔ r.val=1 := by
  rw [← left_in_iff L hL c r]
  constructor <;> intro h <;> linear_combination -h

lemma left_out_ne (L : ℕ) (hL : 2≤L) (c : Ring L) (r : Fin (L+1)) :
    leftSite L c r-1≠rightSite L c r := by
  intro h
  have hd := site_diff L c r
  have he : ((r.val:Ring L)+1)=0 := by linear_combination -hd-h
  have hh : ((r.val+1:ℕ):Ring L)=0 := by push_cast; exact he
  have hv := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt (by have := r.isLt; omega),ZMod.val_zero] at hv
  omega

lemma right_out_ne (L : ℕ) (hL : 2≤L) (c : Ring L) (r : Fin (L+1)) :
    rightSite L c r+1≠leftSite L c r := by
  intro h
  apply left_out_ne L hL c r
  linear_combination -h

private noncomputable def sReal (d : ℕ) : ℝ := ((d:ℝ)-1)/2

lemma enhanced_scale {d : ℕ} (hd : 3≤d) :
    (2:ℂ)⁻¹*enhanced d = (weight (sReal d) 0:ℂ) := by
  unfold enhanced weight sReal
  simp only [if_true]
  have hd1 : (3:ℝ)≤d := by exact_mod_cast hd
  have h1 : 0≤2*((d:ℝ)-2) := by linarith
  have h2 : 0≤(d:ℝ)-1 := by linarith
  have h3 : 0≤((d:ℝ)-1)/2*(2*(((d:ℝ)-1)/2)-1) := mul_nonneg (by linarith) (by linarith)
  have hs : (Real.sqrt (2*((d:ℝ)-2))*Real.sqrt ((d:ℝ)-1)/2)^2 =
      (Real.sqrt (((d:ℝ)-1)/2*(2*(((d:ℝ)-1)/2)-1)))^2 := by
    rw [div_pow,mul_pow,Real.sq_sqrt h1,Real.sq_sqrt h2,Real.sq_sqrt h3]
    ring
  have he : Real.sqrt (2*((d:ℝ)-2))*Real.sqrt ((d:ℝ)-1)/2 =
      Real.sqrt (((d:ℝ)-1)/2*(2*(((d:ℝ)-1)/2)-1)) := by
    nlinarith [div_nonneg (mul_nonneg (Real.sqrt_nonneg (2*((d:ℝ)-2))) (Real.sqrt_nonneg ((d:ℝ)-1))) (by norm_num : (0:ℝ)≤2),
      Real.sqrt_nonneg (((d:ℝ)-1)/2*(2*(((d:ℝ)-1)/2)-1))]
  have hh := congrArg Complex.ofReal he
  push_cast at hh ⊢
  linear_combination hh

lemma ordinary_scale (d : ℕ) : (2:ℂ)⁻¹*((d:ℂ)-1) = (sReal d:ℂ) := by
  unfold sReal
  push_cast
  ring

private noncomputable def extendPair {L : ℕ} (f : PairIndex L → ℂ) (c : Ring L) (r : ℕ) : ℂ :=
  if hr : r < L+1 then f (c,⟨r,hr⟩) else 0

lemma extendPair_at {L : ℕ} (f : PairIndex L → ℂ) (c : Ring L) (r : Fin (L+1)) :
    extendPair f c r.val=f (c,r) := by
  simp [extendPair,r.isLt]

lemma moved_at {L d : ℕ} (hd : 3≤d) (f : PairIndex L → ℂ) (x y : Ring L)
    (c : Ring L) (r : Fin (L+1)) (h : countPair x y=configuration L c r) :
    insertPair hd f (pairOccupation hd x y)=extendPair f c r.val := by
  have he : pairOccupation hd x y=cfg hd (c,r) := by
    rw [← pairOccupation_cfg hd (c,r)]
    exact pairOccupation_congr hd _ _ _ _ h
  rw [he,insertPair_at,extendPair_at]

/-- The exact two-excitation row in the original Hamiltonian for d≥3. -/
theorem pairAction_exact {L d : ℕ} (hL : 2≤L) (hd : 3≤d)
    (f : PairIndex L → ℂ) (c : Ring L) (r : Fin (L+1)) :
    (hamiltonian (2*L+1) d).mulVec (insertPair hd f) (cfg hd (c,r)) =
    (((2*L+1:ℕ):ℂ)*((sReal d:ℂ))^2-4*(sReal d:ℂ))*f (c,r) +
      pairAction L (sReal d) (extendPair f) c r.val := by
  let x := leftSite L c r
  let y := rightSite L c r
  rw [site_row hL hd (c,r),insertPair_at]
  change _ + (2:ℂ)⁻¹ * (hopPair hd x y (x+1) (insertPair hd f)
    + (if x=y then 0 else hopPair hd y x (y+1) (insertPair hd f)) +
    (hopPair hd x y (x-1) (insertPair hd f)
    + (if x=y then 0 else hopPair hd y x (y-1) (insertPair hd f)))) = _
  unfold hopPair pairAction
  have heq : x=y ↔ r.val=0 := left_eq_right_iff L c r
  have hin : x+1=y ↔ r.val=1 := left_in_iff L hL c r
  have hin' : y-1=x ↔ r.val=1 := right_in_iff L hL c r
  have hout : x-1≠y := left_out_ne L hL c r
  have hout' : y+1≠x := right_out_ne L hL c r
  have hcast : ((d:ℂ)-1)/2=(sReal d:ℂ) := by simp [sReal]
  rw [hcast,extendPair_at]
  by_cases hr0 : r.val=0
  · have hxy := heq.mpr hr0
    have hrlt : r.val < L := by omega
    have houtl := moved_at hd f (x-1) y (c-half L) ⟨r.val+1,by omega⟩ (outward_left L c r hrlt)
    have houtr := moved_at hd f x (y+1) (c+half L) ⟨r.val+1,by omega⟩ (outward_right L c r hrlt)
    have he : pairOccupation hd (x+1) y = pairOccupation hd x (y+1) := by rw [hxy,pairOccupation_comm hd (y+1) y]
    rw [he,houtl,houtr]
    simp only [hxy,if_true,true_or,zero_add,add_zero,hr0,weight,show L≠0 by omega]
    simp [show 0≠L by omega]
    rw [mul_add,←mul_assoc,←mul_assoc,enhanced_scale hd]
    simp [weight]
    ring
  · have hrpos : 0 < r.val := by omega
    have hxy : x≠y := fun h => hr0 (heq.mp h)
    have hyx := Ne.symm hxy
    have hil := moved_at hd f (x+1) y (c+half L) ⟨r.val-1,by omega⟩ (inward_left L c r hrpos)
    have hir0 := moved_at hd f x (y-1) (c-half L) ⟨r.val-1,by omega⟩ (inward_right L c r hrpos)
    have hir : insertPair hd f (pairOccupation hd (y-1) x) = extendPair f (c-half L) (r.val-1) := by
      rw [pairOccupation_comm hd (y-1) x]; exact hir0
    rw [hil,hir]
    simp only [hxy,hyx,false_or,if_false,hin,hin',hout,hout']
    by_cases hre : r.val=L
    · have hr' : r=⟨L,by omega⟩ := Fin.ext hre
      have hol : insertPair hd f (pairOccupation hd (x-1) y)=extendPair f (c-half L) L := by
        apply moved_at hd f _ _ _ ⟨L,by omega⟩
        dsimp [x,y]; rw [hr']; exact outward_left_end L c
      have hor : insertPair hd f (pairOccupation hd (y+1) x)=extendPair f (c+half L) L := by
        rw [pairOccupation_comm hd (y+1) x]
        apply moved_at hd f _ _ _ ⟨L,by omega⟩
        dsimp [x,y]; rw [hr']; exact outward_right_end L c
      rw [hol,hor]
      simp [hre,show L≠0 by omega,show L≠1 by omega,weight,show L-1≠0 by omega]
      rw [← ordinary_scale d]
      ring
    · have hrlt : r.val < L := by have := r.isLt; omega
      have hol := moved_at hd f (x-1) y (c-half L) ⟨r.val+1,by omega⟩ (outward_left L c r hrlt)
      have hor0 := moved_at hd f x (y+1) (c+half L) ⟨r.val+1,by omega⟩ (outward_right L c r hrlt)
      have hor : insertPair hd f (pairOccupation hd (y+1) x)=extendPair f (c+half L) (r.val+1) := by
        rw [pairOccupation_comm hd (y+1) x]; exact hor0
      rw [hol,hor]
      by_cases hr1 : r.val=1
      · simp [hre,hr1,weight,show 1≠L by omega]
        have he := enhanced_scale hd
        simp only [weight,if_true] at he
        rw [← he,← ordinary_scale d]
        ring
      · simp [hre,hr0,hr1,weight,show r.val-1≠0 by omega]
        rw [← ordinary_scale d]
        ring
end A2Motion
end


/-! Verified development module: A2Complex -/
section

open Matrix BigOperators
open A2Comparison A2Jacobi
namespace A2Complex
private noncomputable def complexJac (L : ℕ) (b u t e : ℝ) :
    Matrix (Fin (L+1)) (Fin (L+1)) ℂ :=
  (jac L b u t e).map Complex.ofReal

lemma re_eigen {L : ℕ} {b u t e E : ℝ} {v : Fin (L+1) → ℂ}
    (h : complexJac L b u t e *ᵥ v = (E:ℂ) • v) :
    jac L b u t e *ᵥ (fun i => (v i).re) = E • (fun i => (v i).re) := by
  funext i
  have hi := congrArg Complex.re (congrFun h i)
  simpa [complexJac,Matrix.mulVec,dotProduct,Complex.re_sum,Complex.mul_re] using hi

lemma im_eigen {L : ℕ} {b u t e E : ℝ} {v : Fin (L+1) → ℂ}
    (h : complexJac L b u t e *ᵥ v = (E:ℂ) • v) :
    jac L b u t e *ᵥ (fun i => (v i).im) = E • (fun i => (v i).im) := by
  funext i
  have hi := congrArg Complex.im (congrFun h i)
  simpa [complexJac,Matrix.mulVec,dotProduct,Complex.im_sum,Complex.mul_im] using hi

theorem complex_min_bound {L : ℕ} {b u t e E : ℝ}
    (hmin : ∀ μ : ℝ, ∀ y : Fin (L+1) → ℝ, y ≠ 0 →
      jac L b u t e *ᵥ y=μ • y → E≤μ)
    (μ : ℝ) (v : Fin (L+1) → ℂ) (hv : v≠0)
    (he : complexJac L b u t e *ᵥ v = (μ:ℂ) • v) : E≤μ := by
  by_cases hr : (fun i => (v i).re)=0
  · have hi : (fun i => (v i).im)≠0 := by
      intro hh
      apply hv
      funext i
      apply Complex.ext
      · exact congrFun hr i
      · exact congrFun hh i
    exact hmin μ _ hi (im_eigen he)
  · exact hmin μ _ hr (re_eigen he)

lemma real_to_complex_eigen {L : ℕ} {b u t e E : ℝ} {v : Fin (L+1) → ℝ}
    (h : jac L b u t e *ᵥ v=E • v) :
    complexJac L b u t e *ᵥ (fun i => (v i:ℂ)) = (E:ℂ) • (fun i => (v i:ℂ)) := by
  funext i
  have hi := congrArg Complex.ofReal (congrFun h i)
  simpa [complexJac,Matrix.mulVec,dotProduct] using hi

private noncomputable def gauge {L : ℕ} (v : Fin (L+1) → ℂ) : Fin (L+1) → ℂ :=
  fun i => (-1:ℂ)^i.val * v i

lemma gauge_twice {L : ℕ} (v : Fin (L+1) → ℂ) : gauge (gauge v)=v := by
  funext i
  simp only [gauge,←mul_assoc,←mul_pow]
  norm_num

lemma gauge_nonzero {L : ℕ} {v : Fin (L+1) → ℂ} (hv : v≠0) : gauge v≠0 := by
  intro h
  apply hv
  rw [← gauge_twice v,h]
  funext i
  simp [gauge]

lemma gauge_entry (L : ℕ) (b u t e : ℝ) (i j : Fin (L+1)) :
    complexJac L b u (-t) e i j * (-1:ℂ)^j.val =
      (-1:ℂ)^i.val * complexJac L b u t e i j := by
  simp only [complexJac,Matrix.map_apply,jac]
  by_cases hij : i=j
  · subst j
    simp [show i.val+1≠i.val by omega]
    ring
  by_cases hj : j.val+1=i.val
  · have hi : ¬ i.val+1=j.val := by omega
    simp only [hij,if_false,if_true,hj,hi,zero_sub,sub_zero,Complex.ofReal_neg,Complex.ofReal_mul]
    rw [← hj,pow_succ]
    ring
  by_cases hi : i.val+1=j.val
  · simp only [hij,if_false,if_true,hj,hi,zero_sub,sub_zero,Complex.ofReal_neg,Complex.ofReal_mul]
    rw [← hi,pow_succ]
    ring
  · simp [hij,hj,hi]

theorem gauge_action {L : ℕ} (b u t e : ℝ) (v : Fin (L+1) → ℂ) :
    complexJac L b u (-t) e *ᵥ gauge v = gauge (complexJac L b u t e *ᵥ v) := by
  funext i
  simp only [gauge,Matrix.mulVec,dotProduct,← Finset.mul_sum,←mul_assoc,gauge_entry]
  rw [Finset.mul_sum]
  simp only [mul_assoc]

theorem gauge_eigen {L : ℕ} {b u t e E : ℝ} {v : Fin (L+1) → ℂ}
    (h : complexJac L b u t e *ᵥ v = (E:ℂ) • v) :
    complexJac L b u (-t) e *ᵥ gauge v = (E:ℂ) • gauge v := by
  rw [gauge_action,h]
  funext i; simp [gauge]; ring

lemma real_eigen_zero_first {L : ℕ} (hL : 2≤L) {b u t e E : ℝ}
    (hb : b≠0) (ht : t≠0) (v : Fin (L+1) → ℝ)
    (he : jac L b u t e *ᵥ v=E • v) (hz : v 0=0) :
    v=0 := by
  have he' : ∀ i≤L, act L b u t e (extend v) i = E*extend v i := by
    intro i hi
    let j : Fin (L+1) := ⟨i,by omega⟩
    have hh := congrFun he j
    rw [jac_action] at hh
    simpa [j,extend,show i < L+1 by omega] using hh
  have hz' : extend v 0=0 := by simpa [extend] using hz
  have hh := eigen_zero_first hL hb ht _ he' hz'
  funext i
  simpa [extend_at] using hh i.val (by have := i.isLt; omega)

theorem complex_eigen_zero_first {L : ℕ} (hL : 2≤L) {b u t e E : ℝ}
    (hb : b≠0) (ht : t≠0) (v : Fin (L+1) → ℂ)
    (he : complexJac L b u t e *ᵥ v=(E:ℂ) • v) (hz : v 0=0) :
    v=0 := by
  have hr := real_eigen_zero_first hL hb ht _ (re_eigen he) (by simp [hz])
  have hi := real_eigen_zero_first hL hb ht _ (im_eigen he) (by simp [hz])
  funext i
  apply Complex.ext
  · exact congrFun hr i
  · exact congrFun hi i
end A2Complex
end


/-! Verified development module: A2Momentum -/
section
open A2Basis A2FourierBlock
namespace A2Momentum

lemma min_cos_identity (L : ℕ) :
    Real.cos (2*Real.pi*(L:ℝ)/(2*L+1:ℕ)) =
      -Real.cos (Real.pi/(2*L+1:ℕ)) := by
  push_cast
  rw [show 2*Real.pi*(L:ℝ)/(2*(L:ℝ)+1) = Real.pi - Real.pi/(2*(L:ℝ)+1) by
    field_simp <;> ring,Real.cos_pi_sub]

lemma half_injective (L : ℕ) : Function.Injective (fun k : Ring L => half L*k) := by
  intro a b h
  have hh := congrArg (fun k : Ring L => 2*k) h
  simpa only [← mul_assoc,two_half,one_mul] using hh

lemma half_one_val (L : ℕ) (hL : 2 ≤ L) : (half L).val=L+1 := by
  unfold half
  exact ZMod.val_natCast_of_lt (by omega)

lemma half_neg_val (L : ℕ) (hL : 2 ≤ L) : (-half L).val=L := by
  have h : -half L=(L:Ring L) := by
    unfold half
    push_cast
    linear_combination -ring_modulus L
  rw [h]
  exact ZMod.val_natCast_of_lt (by omega)

theorem cval_min (L : ℕ) (hL : 2 ≤ L) (k : Ring L) :
    -Real.cos (Real.pi/(2*L+1:ℕ)) ≤ cval L k ∧
    (cval L k = -Real.cos (Real.pi/(2*L+1:ℕ)) ↔ k=1 ∨ k= -1) := by
  have hh := SpinFourier.cos_min_odd (n:=2*L+1)
    (by omega) (show Odd (2*L+1) from ⟨L,by omega⟩) (ZMod.val_lt (half L*k))
  have hdiv : (2*L+1)/2=L := by omega
  rw [hdiv,min_cos_identity] at hh
  unfold cval
  refine ⟨hh.1,?_⟩
  rw [eq_comm,hh.2]
  constructor
  · intro h
    rcases h with h | h
    · right
      apply half_injective L
      apply ZMod.val_injective (2*L+1)
      dsimp only
      rw [mul_neg,mul_one,half_neg_val L hL]
      exact h
    · left
      apply half_injective L
      apply ZMod.val_injective (2*L+1)
      dsimp only
      rw [mul_one,half_one_val L hL]
      exact h
  · rintro (rfl|rfl)
    · right; rw [mul_one,half_one_val L hL]
    · left
      rw [mul_neg,mul_one,half_neg_val L hL]

theorem nonzero_cos_upper (L : ℕ) (hL : 2 ≤ L) (k : Ring L) (hk : k ≠ 0) :
    cval L k < Real.cos (Real.pi/(2*L+1:ℕ)) := by
  let n : ℕ := 2*L+1
  let j := (half L*k).val
  have hj : j < n := ZMod.val_lt _
  have hj0 : j≠0 := by
    intro h
    apply hk
    apply half_injective L
    dsimp only
    rw [mul_zero]
    apply ZMod.val_injective n
    simpa [j] using h
  let m := min j (n-j)
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hm' : m ≤ L := by dsimp [m,n] at *; omega
  have hn : 0 < (n:ℝ) := by positivity
  have he : Real.cos (2*Real.pi*j/(n:ℝ)) = Real.cos (2*Real.pi*m/(n:ℝ)) := by
    by_cases h : j ≤ n-j
    · simp [m,min_eq_left h]
    · have h' : n-j ≤ j := by omega
      rw [show m=n-j from min_eq_right h',Nat.cast_sub (by omega : j≤n)]
      rw [show 2*Real.pi*((n:ℝ)-(j:ℝ))/(n:ℝ) = 2*Real.pi-2*Real.pi*j/(n:ℝ) by field_simp <;> ring,Real.cos_two_pi_sub]
  unfold cval
  change Real.cos (2*Real.pi*j/(n:ℝ)) < _
  rw [he]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi
  · positivity
  · apply (div_le_iff₀ hn).2
    have h : (2:ℝ)*m ≤ n := by exact_mod_cast (show 2*m≤n by dsimp [n]; omega)
    nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  · change Real.pi / (n:ℝ) < 2*Real.pi*m/(n:ℝ)
    apply (div_lt_div_iff_of_pos_right hn).2
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le,Real.pi_pos]

theorem other_momentum_abs (L : ℕ) (hL : 2 ≤ L) (k : Ring L)
    (h0 : k≠0) (h1 : k≠1) (hm1 : k≠ -1) :
    |cval L k| < Real.cos (Real.pi/(2*L+1:ℕ)) := by
  rw [abs_lt]
  refine ⟨lt_of_le_of_ne (cval_min L hL k).1 ?_, nonzero_cos_upper L hL k h0⟩
  intro he
  exact ((cval_min L hL k).2.mp he.symm).elim h1 hm1

end A2Momentum
end


/-! Verified development module: A2Spectral -/
section
open Matrix BigOperators
open A2Comparison A2Jacobi A2Complex A2Basis A2FourierBlock A2Momentum
namespace A2Spectral

lemma positive_embed_eigen {L : ℕ} {b u t e E : ℝ} (v : ℕ → ℝ)
    (hv : ∀ i ≤ L, 0 < v i)
    (he : ∀ i ≤ L, act L b u t e v i=E*v i) :
    ∃ x : Fin (L+1) → ℝ, x ≠ 0  ∧  jac L b u t e *ᵥ x=E • x := by
  refine ⟨fun i=>v i.val,?_,?_⟩
  · intro hzero
    have hh := congrFun hzero (0:Fin (L+1))
    have hp := hv 0 (by omega)
    simp at hh; linarith
  · funext i
    rw [jac_action]
    have hext : ∀ k ≤ L, extend (fun i : Fin (L+1)=>v i.val) k=v k := by
      intro k hk; simp [extend,show k < L+1 by omega]
    unfold act
    rw [hext i.val (by have := i.isLt; omega),
      hext (i.val-1) (by have := i.isLt; omega)]
    by_cases hi : i.val=L
    · have hh := he i.val (by have := i.isLt; omega)
      simpa [act,hi] using hh
    · rw [hext (i.val+1) (by have := i.isLt; omega)]
      exact he i.val (by have := i.isLt; omega)

lemma zero_t_eigen_nonneg {L : ℕ} {b u μ : ℝ} (hu : 0 ≤ u)
    (v : Fin (L+1) → ℂ) (hv : v ≠ 0)
    (he : complexJac L b u 0 0 *ᵥ v=(μ:ℂ) • v) : 0 ≤ μ := by
  classical
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    apply hv
    exact funext h
  obtain ⟨i,hi⟩ := hex
  have h := congrFun he i
  simp only [complexJac,Matrix.mulVec,dotProduct,Matrix.map_apply,jac,mul_zero,zero_mul,ite_self,add_zero,sub_zero,Pi.smul_apply,smul_eq_mul] at h
  have hsum : (∑ j : Fin (L+1), ((if i=j then (if i.val=1 then u else 0) else 0:ℝ):ℂ)*v j) =
      ((if i.val=1 then u else 0:ℝ):ℂ)*v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [hsum] at h
  have hh := Complex.ofReal_injective (mul_right_cancel₀ hi h)
  rw [← hh]
  split_ifs <;> linarith

/-- A common target minimum for the concrete normalized Jacobi family, strictly
    below every other moment's real eigenvalues (including complex eigenvectors). -/
theorem all_mode_bound {L : ℕ} (hL : 2 ≤ L) {b u : ℝ} (hb : 0 < b)
    (hu : 0 < u) (hu1 : u < 1) (hb2 : b*b=2*(1-u)) :
    let t := Real.cos (Real.pi/(2*L+1:ℕ))
    ∃ EA : ℝ, EA < 0  ∧ 
      (∃ v : Fin (L+1) → ℂ, v ≠ 0  ∧  complexJac L b u t (-t) *ᵥ v=(EA:ℂ) • v)  ∧ 
      (∀ k : Ring L, ∀ E : ℝ, ∀ v : Fin (L+1) → ℂ, v ≠ 0  → 
        complexJac L b u (-cval L k) (cval L k) *ᵥ v=(E:ℂ) • v  → 
        EA ≤ E  ∧  (k ≠ 1  →  k ≠  -1  →  EA < E)) := by
  dsimp only
  let g : ℝ := Real.pi/(2*L+1:ℕ)
  let t := Real.cos g
  have hg : 0 < g := by dsimp [g]; positivity
  have hgL : g*(2*(L:ℝ)+1)=Real.pi := by
    dsimp [g]; push_cast; field_simp
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hgsmall : g < Real.pi/2 := by nlinarith [mul_le_mul_of_nonneg_left hL' hg.le]
  have ht : 0 < t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hgsmall⟩
  obtain ⟨EA,a,ha,heA,hminA⟩ := exists_positive_act_min L hb ht (u:=u) (e:=-t)
  have hneg : EA < 0 := by
    have hh := heA 0 (by omega)
    rw [act_zero hL] at hh
    have h0 := ha 0 (by omega)
    have h1 := ha 1 (by omega)
    have hh' : EA*a 0 < 0 := by rw [← hh]; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) hb) h1
    exact neg_of_mul_neg_left hh' h0.le
  obtain ⟨v,hv,hev⟩ := positive_embed_eigen a ha heA
  have hcv : (fun i => (v i:ℂ)) ≠ 0 := by
    intro h
    apply hv
    funext i
    exact Complex.ofReal_injective (congrFun h i)
  refine ⟨EA,hneg,⟨_,hcv,real_to_complex_eigen hev⟩,?_⟩
  intro k E w hw hew
  by_cases htarget : k=1 ∨ k= -1
  · have hc : cval L k= -t := (cval_min L hL k).2.mpr htarget
    rw [hc,neg_neg] at hew
    refine ⟨complex_min_bound hminA E w hw hew,?_⟩
    exact fun h1 h2 => False.elim (htarget.elim h1 h2)
  · have h1 : k ≠ 1 := fun h=>htarget (Or.inl h)
    have h2 : k ≠  -1 := fun h=>htarget (Or.inr h)
    suffices hlt : EA < E from ⟨hlt.le,fun _ _=>hlt⟩
    by_cases hk : k=0
    · subst k
      have hc : cval L 0=1 := by simp [cval]
      rw [hc] at hew
      have hgauge := gauge_eigen hew
      rw [neg_neg] at hgauge
      obtain ⟨EB,z,hz,heB,hminB⟩ := exists_positive_act_min L hb (by norm_num : (0:ℝ) < 1) (u:=u) (e:=1)
      have hab := two_magnon_compare hL hb hu hu1 hb2 hg hgL a z ha hz heA heB
      exact hab.trans_le (complex_min_bound hminB E _ (gauge_nonzero hw) hgauge)
    · let c := cval L k
      have habs : |c| < t := other_momentum_abs L hL k hk h1 h2
      have hcmin : -t ≤ c := (cval_min L hL k).1
      by_cases hc0 : c=0
      · change complexJac L b u (-c) c *ᵥ w = _ at hew
        rw [hc0,neg_zero] at hew
        exact hneg.trans_le (zero_t_eigen_nonneg hu.le w hw hew)
      · have hp : 0 < |c| := abs_pos.mpr hc0
        obtain ⟨EB,z,hz,heB,hminB⟩ := exists_positive_act_min L hb hp (u:=u) (e:=c)
        have hAB := compare_other_block hL hb habs.le hcmin (Or.inl habs) a z ha hz heA heB
        have hE : EB ≤ E := by
          by_cases hc : c < 0
          · rw [abs_of_neg hc] at hminB
            exact complex_min_bound hminB E w hw hew
          · have hc' : 0 ≤ c := le_of_not_gt hc
            rw [abs_of_nonneg hc'] at hminB
            have hgauge := gauge_eigen hew
            rw [neg_neg] at hgauge
            exact complex_min_bound hminB E _ (gauge_nonzero hw) hgauge
        exact hAB.trans_le hE
end A2Spectral
end


/-! Verified development module: A2Normalized -/
section

open Matrix BigOperators
open A2Basis A2FourierBlock A2Jacobi A2Complex A2Comparison
namespace A2Normalized

private noncomputable def extendC {L : ℕ} (v : Fin (L+1)  →  ℂ) (i : ℕ) : ℂ :=
  if hi : i < L+1 then v ⟨i,hi⟩ else 0

lemma extendC_at {L : ℕ} (v : Fin (L+1)  →  ℂ) (i : Fin (L+1)) :
    extendC v i.val=v i := by simp [extendC,i.isLt]

lemma extendC_re {L : ℕ} (v : Fin (L+1)  →  ℂ) (i : ℕ) :
    (extendC v i).re=extend (fun j=>(v j).re) i := by
  unfold extendC extend; split_ifs <;> simp

lemma extendC_im {L : ℕ} (v : Fin (L+1)  →  ℂ) (i : ℕ) :
    (extendC v i).im=extend (fun j=>(v j).im) i := by
  unfold extendC extend; split_ifs <;> simp

lemma block_re (L : ℕ) (s c : ℝ) (v : ℕ  →  ℂ) (r : ℕ) :
    (rawBlock L s c v r).re =
      (rawBlock L s c (fun j => ((v j).re:ℂ)) r).re := by
  unfold rawBlock
  split_ifs <;> simp [Complex.add_re,Complex.mul_re]

lemma block_im (L : ℕ) (s c : ℝ) (v : ℕ  →  ℂ) (r : ℕ) :
    (rawBlock L s c v r).im =
      (rawBlock L s c (fun j => ((v j).im:ℂ)) r).re := by
  unfold rawBlock
  split_ifs <;> simp [Complex.add_im,Complex.add_re,Complex.mul_re,Complex.mul_im]

lemma Jac_re {L : ℕ} (b u t e : ℝ) (v : Fin (L+1) → ℂ) (r : Fin (L+1)) :
    ((complexJac L b u t e *ᵥ v) r).re =
      (jac L b u t e *ᵥ (fun i => (v i).re)) r := by
  simp [complexJac,Matrix.mulVec,dotProduct,Complex.re_sum,Complex.mul_re]

lemma Jac_im {L : ℕ} (b u t e : ℝ) (v : Fin (L+1) → ℂ) (r : Fin (L+1)) :
    ((complexJac L b u t e *ᵥ v) r).im =
      (jac L b u t e *ᵥ (fun i => (v i).im)) r := by
  simp [complexJac,Matrix.mulVec,dotProduct,Complex.im_sum,Complex.mul_im]

theorem rawBlock_complex_scaled (L : ℕ) (s c : ℝ) (hs : 1 ≤ s)
    (v : Fin (L+1) → ℂ) (r : Fin (L+1)) :
    rawBlock L s c (extendC v) r.val =
      ((2*s:ℝ):ℂ) * (complexJac L (Real.sqrt (2*(1-1/(2*s)))) (1/(2*s)) (-c) c *ᵥ v) r := by
  apply Complex.ext
  · rw [block_re,real_block_scaled L s c hs]
    simp only [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Jac_re,jac_action]
    congr 1
    congr 1
    funext j
    exact extendC_re v j
  · rw [block_im,real_block_scaled L s c hs]
    simp only [Complex.ofReal_re,Complex.mul_im,Complex.ofReal_im,zero_mul,add_zero,Jac_im,jac_action]
    congr 1
    congr 1
    funext j
    exact extendC_im v j
end A2Normalized
end


/-! Verified development module: A2CenterMode -/
section
open Matrix BigOperators ZMod
open OMA.S_heisenberg_spin_rings_odd_k_rule
open OMA.R_heisenberg_spin_rings_odd_k_rule_R1
open A2Basis A2Ham
namespace A2CenterMode
lemma char_nonzero (L : ℕ) (k : Ring L) : stdAddChar k ≠ 0 :=
  by exact Circle.coe_ne_zero _

lemma char_inverse (L : ℕ) (k : Ring L) : stdAddChar k * stdAddChar (-k)=1 := by
  rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]

lemma shift_mode {L : ℕ} (f : PairIndex L → ℂ) (k : Ring L)
    (h : ∀ c r, f (c-1,r)=stdAddChar (-k)*f (c,r)) :
    ∀ c r, f (c,r)=stdAddChar (c*k)*f (0,r) := by
  intro c r
  have hh : ∀ n : ℕ, f ((n:Ring L),r)=stdAddChar ((n:Ring L)*k)*f (0,r) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have he := h ((n:Ring L)+1) r
      rw [add_sub_cancel_right] at he
      have hn : f ((n:Ring L)+1,r)=stdAddChar k*f ((n:Ring L),r) := by
        rw [he,←mul_assoc,char_inverse,one_mul]
      rw [Nat.cast_succ,hn,ih,add_mul,one_mul,AddChar.map_add_eq_mul]
      ring
  simpa only [ZMod.natCast_zmod_val] using hh c.val

theorem shift_ev_mode {L : ℕ} (f : PairIndex L → ℂ) (hf : f≠0) (μ : ℂ)
    (h : ∀ c r, f (c-1,r)=μ*f (c,r)) :
    ∃ k : Ring L, μ=stdAddChar (-k) ∧
      ∀ c r, f (c,r)=stdAddChar (c*k)*f (0,r) := by
  classical
  have hrow : ∃ r : Fin (L+1), (fun c : Ring L => f (c,r))≠0 := by
    by_contra! hh
    apply hf
    funext p
    exact congrFun (hh p.2) p.1
  obtain ⟨r,hr⟩ := hrow
  let g : Ring L → ℂ := fun c=>f (c,r)
  have hdf : ZMod.dft g≠0 := by
    intro he
    apply hr
    exact ZMod.dft.injective (by simpa using he)
  have hne : ∃ k : Ring L, ZMod.dft g k≠0 := by
    by_contra! hh; exact hdf (funext hh)
  obtain ⟨k,hk⟩ := hne
  have hfun : (fun c => g (c-1))=μ • g := by
    funext c; exact h c r
  have htr := SpinFourier.dft_translate g 1 k
  rw [hfun,_root_.map_smul,Pi.smul_apply,smul_eq_mul,one_mul] at htr
  have hm : μ=stdAddChar (-k) := mul_right_cancel₀ hk htr
  refine ⟨k,hm,shift_mode f k ?_⟩
  simpa [hm] using h

lemma mode_char_shift {L : ℕ} (k c : Ring L) :
    stdAddChar ((c-1)*k)=stdAddChar (-k)*stdAddChar (c*k) := by
  rw [sub_mul,one_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
  ring

lemma pair_mode_nonzero {L : ℕ} (f : PairIndex L → ℂ) (hf : f≠0) (k : Ring L)
    (h : ∀ c r, f (c,r)=stdAddChar (c*k)*f (0,r)) :
    (fun r => f (0,r))≠0 := by
  intro he
  apply hf
  funext p
  rw [h]
  have hh := congrFun he p.2
  simp [hh]

end A2CenterMode
end


/-! Verified development module: A2HalfJac -/
section
open Matrix BigOperators Finset
open A2Comparison A2Jacobi
namespace A2HalfJac

private noncomputable def jacHalf (L : ℕ) (t e : ℝ) :
    Matrix (Fin L) (Fin L) ℝ := (jac L 0 1 t e).submatrix Fin.succ Fin.succ

lemma half_symmetric (L : ℕ) (t e : ℝ) : (jacHalf L t e).IsHermitian := by
  ext i j
  simp only [jacHalf,submatrix_apply,conjTranspose_apply,star_trivial]
  exact congrFun (congrFun (jac_symmetric L 0 1 t e) i.succ) j.succ

lemma half_off (L : ℕ) {t e : ℝ} (ht : 0 < t) (i j : Fin L) (hne : i ≠ j) :
    jacHalf L t e i j ≤ 0 := by
  simp only [jacHalf,submatrix_apply,jac,Fin.val_succ,Fin.succ_inj,if_neg hne]
  unfold bond
  simp only [Nat.succ_ne_zero,if_false,mul_one]
  split_ifs <;> linarith

lemma half_adj (L : ℕ) {t e : ℝ} (ht : 0 < t) (k : ℕ) (hk : k+1 < L) :
    jacHalf L t e ⟨k,by omega⟩ ⟨k+1,hk⟩ < 0 := by
  simp only [jacHalf,submatrix_apply,jac,Fin.val_succ]
  have hne : (⟨k,by omega⟩ : Fin L).succ  ≠  (⟨k+1,hk⟩ : Fin L).succ := by
    intro h; have hh:=congrArg Fin.val h; simp at hh
  simp [hne,show ¬k+1+1=k by omega,bond,ht]

private noncomputable def extendHalf {L : ℕ} (v : Fin L → ℝ) (i : ℕ) : ℝ :=
  if hi : 1 ≤ i  ∧  i ≤ L then v ⟨i-1,by omega⟩ else 0

lemma extendHalf_zero {L : ℕ} (v : Fin L → ℝ) : extendHalf v 0=0 := by simp [extendHalf]

lemma extendHalf_at {L : ℕ} (v : Fin L → ℝ) (i : Fin L) : extendHalf v (i.val+1)=v i := by
  simp [extendHalf,show i.val+1 ≤ L by have := i.isLt; omega]

private noncomputable def liftVec {L : ℕ} (v : Fin L → ℝ) : Fin (L+1) → ℝ :=
  fun i => extendHalf v i.val

lemma extend_lift {L : ℕ} (v : Fin L → ℝ) (i : ℕ) :
    extend (liftVec v) i=extendHalf v i := by
  unfold extend
  split_ifs with h
  · rfl
  · simp [extendHalf,show ¬(1 ≤ i  ∧  i ≤ L) by omega]

lemma full_zero_column (L : ℕ) (t e : ℝ) (i : Fin L) :
    jac L 0 1 t e i.succ 0=0 := by
  unfold jac
  have hne : i.succ  ≠  (0:Fin (L+1)) := Fin.succ_ne_zero _
  simp [hne,bond]

lemma half_action (L : ℕ) (t e : ℝ) (v : Fin L → ℝ) (i : Fin L) :
    (jacHalf L t e *ᵥ v) i = act L 0 1 t e (extendHalf v) (i.val+1) := by
  have h := jac_action L 0 1 t e (liftVec v) i.succ
  have hext : extend (liftVec v)=extendHalf v := funext (extend_lift v)
  simp only [Fin.val_succ,hext] at h
  rw [← h]
  simp only [Matrix.mulVec,dotProduct,jacHalf,submatrix_apply,Fin.sum_univ_succ,liftVec,full_zero_column,zero_mul,zero_add,Fin.val_succ,extendHalf_at]

theorem exists_positive_half (L : ℕ) (hL : 2 ≤ L) {t e : ℝ} (ht : 0 < t) :
    ∃ E : ℝ, ∃ v : ℕ → ℝ,
    v 0=0  ∧  (∀ i, 1 ≤ i  →  i ≤ L  →  0 < v i)  ∧  (∀ i ≤ L, act L 0 1 t e v i=E*v i)  ∧ 
    (∀ μ : ℝ, ∀ y : Fin L → ℝ, y ≠ 0  →  jacHalf L t e *ᵥ y=μ • y  →  E ≤ μ) := by
  obtain ⟨E,x,hx,he,hmin⟩ := A2Perron.positive_path_eigen
    (show 0 < L by omega) (jacHalf L t e) (half_symmetric L t e) (half_off L ht) (half_adj L ht)
  refine ⟨E,extendHalf x,extendHalf_zero x,?_,?_,hmin⟩
  · intro i hi hi'
    have hpos : 1 ≤ i ∧ i ≤ L := ⟨hi,hi'⟩
    rw [extendHalf,dif_pos hpos]
    exact hx _
  · intro i hi
    by_cases h0 : i=0
    · subst i
      rw [act_zero hL,extendHalf_zero]
      ring
    · let j : Fin L := ⟨i-1,by omega⟩
      have h := congrFun he j
      rw [half_action] at h
      have hj : j.val+1=i := by dsimp [j]; omega
      rw [hj] at h
      rw [← hj,extendHalf_at]
      simpa [hj] using h

theorem zero_mode_not_min_half {L : ℕ} (hL : 2 ≤ L) {g : ℝ}
    (hg : 0 < g) (hgL : g*(2*(L:ℝ)+1)=Real.pi) :
    ∃ EA EB : ℝ, EA < EB  ∧ 
      (∃ v : Fin L → ℝ, v ≠ 0  ∧  jacHalf L (Real.cos g) (-Real.cos g) *ᵥ v=EA • v)  ∧ 
      (∀ μ : ℝ, ∀ v : Fin L → ℝ, v ≠ 0  →  jacHalf L 1 1 *ᵥ v=μ • v  →  EB ≤ μ) := by
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hgsmall : g < Real.pi/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hL' hg.le]
  have ht : 0 < Real.cos g := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hgsmall⟩
  obtain ⟨EA,v,hv0,hv,hA,hminA⟩ := exists_positive_half L hL ht (e:= -Real.cos g)
  obtain ⟨EB,z,hz0,hz,hB,hminB⟩ := exists_positive_half L hL (by norm_num : (0:ℝ) < 1) (e:=1)
  refine ⟨EA,EB,two_magnon_compare_half hL hg hgL v z hv0 hz0 hv hz hA hB,⟨fun i=>v (i.val+1),?_,?_⟩,hminB⟩
  · intro h
    let i : Fin L := ⟨0,by omega⟩
    have hh := congrFun h i
    have hp := hv 1 (by omega) (by omega)
    change v 1=0 at hh
    linarith
  · funext i
    rw [half_action]
    have hext : ∀ k ≤ L, extendHalf (fun i : Fin L=>v (i.val+1)) k=v k := by
      intro k hk
      by_cases h0 : k=0
      · simp [h0,extendHalf_zero,hv0]
      · simp [extendHalf,show 1 ≤ k  ∧  k ≤ L by omega,show k-1+1=k by omega]
    unfold act
    rw [hext (i.val+1) (by have := i.isLt; omega),hext (i.val+1-1) (by have := i.isLt; omega)]
    by_cases hi : i.val+1=L
    · have hh := hA (i.val+1) (by omega)
      simpa [act,hi] using hh
    · rw [hext (i.val+1+1) (by have := i.isLt; omega)]
      exact hA (i.val+1) (by have := i.isLt; omega)

end A2HalfJac
end


/-! Verified development module: A2HalfCompare -/
section
open Matrix BigOperators Finset
open A2Comparison A2HalfJac
namespace A2HalfCompare

theorem compare_other_half {L : ℕ} (hL : 2  ≤  L)
    {p t e EA EB : ℝ} (hpt : p  ≤  t) (he : -t  ≤  e) (hstrict : p < t ∨ -t < e)
    (v z : ℕ  →  ℝ) (hv0 : v 0=0) (hz0 : z 0=0)
    (hv : ∀ i, 1  ≤  i  →  i  ≤  L  →  0 < v i) (hz : ∀ i, 1  ≤  i  →  i  ≤  L  →  0 < z i)
    (hA : ∀ i  ≤  L, act L 0 1 t (-t) v i=EA*v i)
    (hB : ∀ i  ≤  L, act L 0 1 p e z i=EB*z i) : EA < EB := by
  have hv' (i : ℕ) (hi : i  ≤  L) : 0  ≤  v i := by
    by_cases h : i=0
    · simp [h,hv0]
    · exact (hv i (by omega) hi).le
  have hz' (i : ℕ) (hi : i  ≤  L) : 0  ≤  z i := by
    by_cases h : i=0
    · simp [h,hz0]
    · exact (hz i (by omega) hi).le
  have hs : 0 < ∑ i ∈ range (L+1), z i*v i := by
    apply Finset.sum_pos'
    · intro i hi
      have hi' : i  ≤  L := by simpa using Finset.mem_range.mp hi
      exact mul_nonneg (hz' i hi') (hv' i hi')
    · exact ⟨1,mem_range.mpr (by omega),mul_pos (hz 1 (by omega) (by omega)) (hv 1 (by omega) (by omega))⟩
  apply compare_strict_nonneg L 0 1 p e EB EA z v hz' hv' hs hB
  · intro i hi
    have hh := hA i hi
    by_cases h0 : i=0
    · subst i; rw [act_zero hL,hv0]; ring_nf; norm_num
    by_cases h1 : i=1
    · subst i
      rw [act_one hL] at hh ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hpt) (hv 2 (by omega) hL).le]
    by_cases h : i=L
    · subst i
      rw [act_end hL] at hh ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hpt) (hv (L-1) (by omega) (by omega)).le,
        mul_nonneg (show 0  ≤  e+t by linarith) (hv L (by omega) (le_refl _)).le]
    · rw [act_mid (by omega) (by omega)] at hh ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hpt) (hv (i-1) (by omega) (by omega)).le,
        mul_nonneg (sub_nonneg.mpr hpt) (hv (i+1) (by omega) (by omega)).le]
  · refine ⟨L,le_refl _,hz L (by omega) (le_refl _),?_⟩
    have hh := hA L (le_refl _)
    rw [act_end hL] at hh ⊢
    rcases hstrict with hp|he'
    · nlinarith [mul_pos (sub_pos.mpr hp) (hv (L-1) (by omega) (by omega)),
        mul_nonneg (show 0 ≤ e+t by linarith) (hv L (by omega) (le_refl _)).le]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hpt) (hv (L-1) (by omega) (by omega)).le,
        mul_pos (show 0 < e+t by linarith) (hv L (by omega) (le_refl _))]

theorem eigen_zero_first_half {L : ℕ} (hL : 2 ≤ L) {t e E : ℝ}
    (ht : t ≠ 0) (v : ℕ  →  ℝ) (hv0 : v 0=0) (hv1 : v 1=0)
    (he : ∀ i  ≤  L, act L 0 1 t e v i=E*v i) : ∀ i  ≤  L, v i=0 := by
  have h2 : v 2=0 := by
    have hh := he 1 (by omega)
    rw [act_one hL,hv0,hv1] at hh
    simp only [mul_zero,sub_zero,zero_sub,neg_eq_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left ht
  have hind : ∀ k, k+1  ≤  L  →  v k=0  ∧  v (k+1)=0 := by
    intro k
    induction k with
    | zero => intro h; exact ⟨hv0,hv1⟩
    | succ k ih =>
      intro hk
      have hk' : k+1  ≤  L := by omega
      obtain ⟨ha,hb⟩ := ih hk'
      refine ⟨hb,?_⟩
      by_cases h0 : k=0
      · subst k; exact h2
      · have hh := he (k+1) hk'
        rw [act_mid (by omega) (by omega),Nat.add_sub_cancel,ha,hb] at hh
        simp only [mul_zero,zero_sub,sub_zero,neg_eq_zero,neg_mul] at hh
        exact (mul_eq_zero.mp hh).resolve_left ht
  intro i hi
  by_cases h : i=L
  · subst i
    have hh := (hind (L-1) (by omega)).2
    simpa [show L-1+1=L by omega] using hh
  · exact (hind i (by omega)).1

end A2HalfCompare
end


/-! Verified development module: A2HalfComplex -/
section
open Matrix BigOperators
open A2Comparison A2HalfJac A2HalfCompare
namespace A2HalfComplex

private noncomputable def cJacHalf (L : ℕ) (t e : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  (jacHalf L t e).map Complex.ofReal

lemma re_eigen {L : ℕ} {t e E : ℝ} {v : Fin L  →  ℂ}
    (h : cJacHalf L t e *ᵥ v=(E:ℂ) • v) :
    jacHalf L t e *ᵥ (fun i => (v i).re)=E • (fun i => (v i).re) := by
  funext i
  have hi := congrArg Complex.re (congrFun h i)
  simpa [cJacHalf,Matrix.mulVec,dotProduct,Complex.re_sum,Complex.mul_re] using hi

lemma im_eigen {L : ℕ} {t e E : ℝ} {v : Fin L  →  ℂ}
    (h : cJacHalf L t e *ᵥ v=(E:ℂ) • v) :
    jacHalf L t e *ᵥ (fun i => (v i).im)=E • (fun i => (v i).im) := by
  funext i
  have hi := congrArg Complex.im (congrFun h i)
  simpa [cJacHalf,Matrix.mulVec,dotProduct,Complex.im_sum,Complex.mul_im] using hi

theorem cHalf_min_bound {L : ℕ} {t e E : ℝ}
    (hmin : ∀ μ : ℝ, ∀ y : Fin L  →  ℝ, y ≠ 0  →  jacHalf L t e *ᵥ y=μ • y  →  E ≤ μ)
    (μ : ℝ) (v : Fin L  →  ℂ) (hv : v ≠ 0)
    (he : cJacHalf L t e *ᵥ v=(μ:ℂ) • v) : E ≤ μ := by
  by_cases hr : (fun i => (v i).re)=0
  · have hi : (fun i => (v i).im) ≠ 0 := by
      intro hh
      apply hv
      funext i
      apply Complex.ext
      · exact congrFun hr i
      · exact congrFun hh i
    exact hmin μ _ hi (im_eigen he)
  · exact hmin μ _ hr (re_eigen he)

lemma real_to_cHalf {L : ℕ} {t e E : ℝ} {v : Fin L  →  ℝ}
    (h : jacHalf L t e *ᵥ v=E • v) :
    cJacHalf L t e *ᵥ (fun i => (v i:ℂ))=(E:ℂ) • (fun i => (v i:ℂ)) := by
  funext i
  have hi := congrArg Complex.ofReal (congrFun h i)
  simpa [cJacHalf,Matrix.mulVec,dotProduct] using hi

private noncomputable def gaugeHalf {L : ℕ} (v : Fin L  →  ℂ) : Fin L  →  ℂ :=
  fun i => (-1:ℂ)^(i.val+1)*v i

lemma gaugeHalf_twice {L : ℕ} (v : Fin L  →  ℂ) : gaugeHalf (gaugeHalf v)=v := by
  funext i; simp only [gaugeHalf,←mul_assoc,←mul_pow]; norm_num

lemma gaugeHalf_nonzero {L : ℕ} {v : Fin L  →  ℂ} (hv : v ≠ 0) : gaugeHalf v ≠ 0 := by
  intro h; apply hv
  rw [← gaugeHalf_twice v,h]
  funext i; simp [gaugeHalf]

lemma gaugeHalf_entry (L : ℕ) (t e : ℝ) (i j : Fin L) :
    cJacHalf L (-t) e i j * (-1:ℂ)^(j.val+1)=
      (-1:ℂ)^(i.val+1)*cJacHalf L t e i j :=
  A2Complex.gauge_entry L 0 1 t e i.succ j.succ

theorem gaugeHalf_eigen {L : ℕ} {t e E : ℝ} {v : Fin L  →  ℂ}
    (h : cJacHalf L t e *ᵥ v=(E:ℂ) • v) :
    cJacHalf L (-t) e *ᵥ gaugeHalf v=(E:ℂ) • gaugeHalf v := by
  have ha : cJacHalf L (-t) e *ᵥ gaugeHalf v = gaugeHalf (cJacHalf L t e *ᵥ v) := by
    funext i
    simp only [gaugeHalf,Matrix.mulVec,dotProduct,←mul_assoc,gaugeHalf_entry]
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  rw [ha,h]
  funext i; simp [gaugeHalf]; ring

lemma real_zero_first_half {L : ℕ} (hL : 2 ≤ L) {t e E : ℝ} (ht : t ≠ 0)
    (v : Fin L  →  ℝ) (he : jacHalf L t e *ᵥ v=E • v)
    (hz : v ⟨0,by omega⟩=0) : v=0 := by
  have he' : ∀ i ≤ L, act L 0 1 t e (extendHalf v) i=E*extendHalf v i := by
    intro i hi
    by_cases h0 : i=0
    · subst i; rw [act_zero hL,extendHalf_zero]; ring
    · let j : Fin L := ⟨i-1,by omega⟩
      have hh := congrFun he j
      rw [half_action] at hh
      have hj : j.val+1=i := by dsimp [j]; omega
      rw [hj] at hh
      rw [←hj,extendHalf_at]
      simpa [hj] using hh
  have h1 : extendHalf v 1=0 := by
    have hh := extendHalf_at v ⟨0,by omega⟩
    exact hh.trans hz
  have hh := eigen_zero_first_half hL ht _ (extendHalf_zero v) h1 he'
  funext i
  simpa [extendHalf_at] using hh (i.val+1) (by have := i.isLt; omega)

theorem complex_zero_first_half {L : ℕ} (hL : 2 ≤ L) {t e E : ℝ} (ht : t ≠ 0)
    (v : Fin L  →  ℂ) (he : cJacHalf L t e *ᵥ v=(E:ℂ) • v)
    (hz : v ⟨0,by omega⟩=0) : v=0 := by
  have hr := real_zero_first_half hL ht _ (re_eigen he) (by simp [hz])
  have hi := real_zero_first_half hL ht _ (im_eigen he) (by simp [hz])
  funext i
  apply Complex.ext
  · exact congrFun hr i
  · exact congrFun hi i

end A2HalfComplex
end


/-! Verified development module: A2HalfSpectral -/
section
open Matrix BigOperators
open A2Comparison A2HalfJac A2HalfCompare A2HalfComplex A2Basis A2FourierBlock A2Momentum
namespace A2HalfSpectral

lemma positive_embed_half {L : ℕ} (hL : 2 ≤ L) {t e E : ℝ} (v : ℕ → ℝ)
    (hv0 : v 0=0) (hv : ∀ i, 1 ≤ i → i ≤ L → 0 < v i)
    (he : ∀ i ≤ L, act L 0 1 t e v i=E*v i) :
    ∃ x : Fin L → ℝ, x ≠ 0 ∧ jacHalf L t e *ᵥ x=E • x := by
  refine ⟨fun i=>v (i.val+1),?_,?_⟩
  · intro h
    let i : Fin L := ⟨0,by omega⟩
    have hh := congrFun h i
    have hp := hv 1 (by omega) (by omega)
    change v 1=0 at hh
    linarith
  · funext i
    rw [half_action]
    have hext : ∀ k ≤ L, extendHalf (fun i : Fin L=>v (i.val+1)) k=v k := by
      intro k hk
      by_cases h0 : k=0
      · simp [h0,extendHalf_zero,hv0]
      · simp [extendHalf,show 1 ≤ k ∧ k ≤ L by omega,show k-1+1=k by omega]
    unfold act
    rw [hext (i.val+1) (by have := i.isLt; omega),hext (i.val+1-1) (by have := i.isLt; omega)]
    by_cases hi : i.val+1=L
    · have hh := he (i.val+1) (by omega)
      simpa [act,hi] using hh
    · rw [hext (i.val+1+1) (by have := i.isLt; omega)]
      exact he (i.val+1) (by have := i.isLt; omega)

lemma zero_half_nonneg {L : ℕ} {μ : ℝ}
    (v : Fin L → ℂ) (hv : v ≠ 0) (he : cJacHalf L 0 0 *ᵥ v=(μ:ℂ) • v) : 0 ≤ μ := by
  classical
  have hex : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i,hi⟩ := hex
  have h := congrFun he i
  simp only [cJacHalf,Matrix.mulVec,dotProduct,Matrix.map_apply,jacHalf,submatrix_apply,A2Jacobi.jac,
    Fin.succ_inj,Fin.val_succ,mul_zero,zero_mul,ite_self,add_zero,sub_zero,Pi.smul_apply,smul_eq_mul] at h
  have hsum : (∑ j : Fin L, ((if i=j then (if i.val+1=1 then 1 else 0) else 0:ℝ):ℂ)*v j) =
      ((if i.val+1=1 then 1 else 0:ℝ):ℂ)*v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [hsum] at h
  have hh := Complex.ofReal_injective (mul_right_cancel₀ hi h)
  rw [← hh]
  split_ifs <;> norm_num

theorem all_half_mode_bound {L : ℕ} (hL : 2 ≤ L) :
    let t := Real.cos (Real.pi/(2*L+1:ℕ))
    ∃ EA : ℝ, EA < 0  ∧ 
      (∃ v : Fin L → ℂ, v ≠ 0  ∧  cJacHalf L t (-t) *ᵥ v=(EA:ℂ) • v)  ∧ 
      (∀ k : Ring L, ∀ E : ℝ, ∀ v : Fin L → ℂ, v ≠ 0  → 
        cJacHalf L (-cval L k) (cval L k) *ᵥ v=(E:ℂ) • v  → 
        EA ≤ E  ∧  (k ≠ 1  →  k ≠  -1  →  EA < E)) := by
  dsimp only
  let g : ℝ := Real.pi/(2*L+1:ℕ)
  let t := Real.cos g
  have hg : 0 < g := by dsimp [g]; positivity
  have hgL : g*(2*(L:ℝ)+1)=Real.pi := by
    dsimp [g]; push_cast; field_simp
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hgsmall : g < Real.pi/2 := by nlinarith [mul_le_mul_of_nonneg_left hL' hg.le]
  have ht : 0 < t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hgsmall⟩
  obtain ⟨EA,a,ha0,ha,heA,hminA⟩ := exists_positive_half L hL ht (e:=-t)
  have hneg : EA < 0 := by
    have hh := heA L (le_refl _)
    rw [act_end hL] at hh
    have h0 := ha L (by omega) (le_refl _)
    have h1 := ha (L-1) (by omega) (by omega)
    have hh' : EA*a L < 0 := by rw [← hh]; nlinarith [mul_pos ht h0,mul_pos ht h1]
    exact neg_of_mul_neg_left hh' h0.le
  obtain ⟨v,hv,hev⟩ := positive_embed_half hL a ha0 ha heA
  have hcv : (fun i => (v i:ℂ)) ≠ 0 := by
    intro h
    apply hv
    funext i
    exact Complex.ofReal_injective (congrFun h i)
  refine ⟨EA,hneg,⟨_,hcv,real_to_cHalf hev⟩,?_⟩
  intro k E w hw hew
  by_cases htarget : k=1 ∨ k= -1
  · have hc : cval L k= -t := (cval_min L hL k).2.mpr htarget
    rw [hc,neg_neg] at hew
    refine ⟨cHalf_min_bound hminA E w hw hew,?_⟩
    exact fun h1 h2 => False.elim (htarget.elim h1 h2)
  · have h1 : k ≠ 1 := fun h=>htarget (Or.inl h)
    have h2 : k ≠  -1 := fun h=>htarget (Or.inr h)
    suffices hlt : EA < E from ⟨hlt.le,fun _ _=>hlt⟩
    by_cases hk : k=0
    · subst k
      have hc : cval L 0=1 := by simp [cval]
      rw [hc] at hew
      have hgauge := gaugeHalf_eigen hew
      rw [neg_neg] at hgauge
      obtain ⟨EB,z,hz0,hz,heB,hminB⟩ := exists_positive_half L hL (by norm_num : (0:ℝ) < 1) (e:=1)
      have hab := two_magnon_compare_half hL hg hgL a z ha0 hz0 ha hz heA heB
      exact hab.trans_le (cHalf_min_bound hminB E _ (gaugeHalf_nonzero hw) hgauge)
    · let c := cval L k
      have habs : |c| < t := other_momentum_abs L hL k hk h1 h2
      have hcmin : -t ≤ c := (cval_min L hL k).1
      by_cases hc0 : c=0
      · change cJacHalf L (-c) c *ᵥ w = _ at hew
        rw [hc0,neg_zero] at hew
        exact hneg.trans_le (zero_half_nonneg w hw hew)
      · have hp : 0 < |c| := abs_pos.mpr hc0
        obtain ⟨EB,z,hz0,hz,heB,hminB⟩ := exists_positive_half L hL hp (e:=c)
        have hAB := compare_other_half hL habs.le hcmin (Or.inl habs) a z ha0 hz0 ha hz heA heB
        have hE : EB ≤ E := by
          by_cases hc : c < 0
          · rw [abs_of_neg hc] at hminB
            exact cHalf_min_bound hminB E w hw hew
          · have hc' : 0 ≤ c := le_of_not_gt hc
            rw [abs_of_nonneg hc'] at hminB
            have hgauge := gaugeHalf_eigen hew
            rw [neg_neg] at hgauge
            exact cHalf_min_bound hminB E _ (gaugeHalf_nonzero hw) hgauge
        exact hAB.trans_le hE
end A2HalfSpectral
end


/-! Verified development module: A2HalfBridge -/
section
open Matrix BigOperators
open A2Basis A2Ham A2Hopping
open OMA.S_heisenberg_spin_rings_odd_k_rule
namespace A2HalfBridge

private noncomputable def halfOccupation {L : ℕ} (x y : Ring L) (hxy : x  ≠  y) : Sites L → Fin 2 :=
  fun i => ⟨countPair x y (ZMod.finEquiv (2*L+1) i),
    Nat.lt_of_le_of_lt (countPair_le_one x y _ hxy) (by decide)⟩

lemma halfOcc_val {L : ℕ} (x y : Ring L) (hxy : x  ≠  y) (i : Sites L) :
    ((halfOccupation x y hxy i):ℕ)=countPair x y (ZMod.finEquiv (2*L+1) i) := rfl

lemma halfOcc_congr {L : ℕ} (x y x' y' : Ring L) (hxy : x ≠ y) (hxy' : x' ≠ y')
    (h : countPair x y=countPair x' y') : halfOccupation x y hxy=halfOccupation x' y' hxy' := by
  funext i; apply Fin.ext
  simp only [halfOcc_val,h]

lemma halfOcc_comm {L : ℕ} (x y : Ring L) (hxy : x ≠ y) :
    halfOccupation x y hxy=halfOccupation y x (Ne.symm hxy) :=
  halfOcc_congr x y y x hxy (Ne.symm hxy) (countPair_comm x y)

lemma halfOcc_cfg {L : ℕ} (p : HalfIndex L) :
    halfOccupation (leftSite L p.1 p.2.succ) (rightSite L p.1 p.2.succ)
      (distinct_half_sites L p)=cfgHalf p := rfl

lemma canHop_half {L : ℕ} (x y z : Ring L) (hxy : x ≠ y) (hxz : x ≠ z) (hzy : z ≠ y) :
    CanHop (halfOccupation x y hxy) ((ZMod.finEquiv (2*L+1)).symm x)
      ((ZMod.finEquiv (2*L+1)).symm z) := by
  unfold CanHop
  simp [halfOcc_val,countPair,hxy,hxz.symm,hzy]

lemma cannotHop_half {L : ℕ} (x y : Ring L) (hxy : x ≠ y) :
    ¬ CanHop (halfOccupation x y hxy) ((ZMod.finEquiv (2*L+1)).symm x)
      ((ZMod.finEquiv (2*L+1)).symm y) := by
  simp [CanHop,halfOcc_val,countPair,hxy,hxy.symm]

lemma hop_half {L : ℕ} (x y z : Ring L) (hxy : x ≠ y) (hxz : x ≠ z) (hzy : z ≠ y) :
    hop (halfOccupation x y hxy) ((ZMod.finEquiv (2*L+1)).symm x)
      ((ZMod.finEquiv (2*L+1)).symm z) (canHop_half x y z hxy hxz hzy) =
      halfOccupation z y hzy := by
  funext k
  apply Fin.ext
  let e := ZMod.finEquiv (2*L+1)
  have hh := congrFun (moveCount_pair x y z hxz) (e k)
  by_cases hk : k=e.symm x
  · subst k
    rw [hop_from,halfOcc_val,halfOcc_val]
    simp only [RingEquiv.apply_symm_apply]
    simpa [e,moveCount] using hh
  by_cases hz : k=e.symm z
  · subst k
    have hne : e.symm x  ≠  e.symm z := e.symm.injective.ne hxz
    rw [hop_to _ _ _ hne,halfOcc_val,halfOcc_val]
    simpa [e,moveCount,hxz.symm] using hh
  · have hhx : e k  ≠  x := fun h => hk (e.eq_symm_apply.mpr h)
    have hhz : e k  ≠  z := fun h => hz (e.eq_symm_apply.mpr h)
    rw [hop_other _ _ _ _ _ hk hz,halfOcc_val,halfOcc_val]
    simpa [e,moveCount,hhx,hhz] using hh

lemma half_coeff {L : ℕ} (x y z : Ring L) (hxy : x ≠ y) (hxz : x ≠ z) (hzy : z ≠ y) :
    coeff (halfOccupation x y hxy) ((ZMod.finEquiv (2*L+1)).symm x)
      ((ZMod.finEquiv (2*L+1)).symm z)=1 := by
  simp [coeff,halfOcc_val,countPair,hxy,hxz.symm,hzy] <;> norm_num

private noncomputable def halfHopPair {L : ℕ} (x y z : Ring L) (v : (Sites L → Fin 2) → ℂ) : ℂ :=
  if h : z ≠ y then v (halfOccupation z y h) else 0

lemma hopTerm_half_pair {L : ℕ} (x y z : Ring L) (hxy : x ≠ y) (hxz : x ≠ z)
    (v : (Sites L → Fin 2) → ℂ) :
    hopTerm (halfOccupation x y hxy) ((ZMod.finEquiv (2*L+1)).symm x)
      ((ZMod.finEquiv (2*L+1)).symm z) v = halfHopPair x y z v := by
  unfold hopTerm halfHopPair
  by_cases hzy : z=y
  · subst z
    rw [dif_neg (cannotHop_half x y hxy),dif_neg ((by simp))]
  · rw [dif_pos hzy,dif_pos (canHop_half x y z hxy hxz hzy),
      hop_half x y z hxy hxz hzy,half_coeff x y z hxy hxz hzy,one_mul]

lemma hopTerm_half_zero {L : ℕ} (x y : Ring L) (hxy : x ≠ y) (i j : Sites L)
    (hx : ZMod.finEquiv (2*L+1) i ≠ x) (hy : ZMod.finEquiv (2*L+1) i ≠ y)
    (v : (Sites L → Fin 2) → ℂ) :
    hopTerm (halfOccupation x y hxy) i j v=0 := by
  unfold hopTerm
  rw [dif_neg]
  unfold CanHop
  simp [halfOcc_val,countPair,hx,hy]

theorem sum_hops_half {L : ℕ} (x y : Ring L) (hxy : x ≠ y)
    (next : Ring L → Ring L) (hn : ∀ k, k ≠ next k)
    (v : (Sites L → Fin 2) → ℂ) :
    (∑ k : Ring L, hopTerm (halfOccupation x y hxy)
      ((ZMod.finEquiv (2*L+1)).symm k) ((ZMod.finEquiv (2*L+1)).symm (next k)) v) =
      halfHopPair x y (next x) v + halfHopPair y x (next y) v := by
  classical
  let e := ZMod.finEquiv (2*L+1)
  let f := fun k : Ring L => hopTerm (halfOccupation x y hxy) (e.symm k) (e.symm (next k)) v
  have hz (k : Ring L) (hx : k ≠ x) (hy : k ≠ y) : f k=0 := by
    apply hopTerm_half_zero x y hxy
    · simpa [e] using hx
    · simpa [e] using hy
  have hx : f x=halfHopPair x y (next x) v := hopTerm_half_pair x y (next x) hxy (hn x) v
  have hy : f y=halfHopPair y x (next y) v := by
    dsimp [f,e]
    rw [halfOcc_comm x y hxy,hopTerm_half_pair y x (next y) (Ne.symm hxy) (hn y)]
  change ∑ k, f k = _
  rw [←hx,←hy]
  have hsum : (∑ k ∈ ({x,y}:Finset (Ring L)), f k)=∑ k, f k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    exact hz k hk.1 hk.2
  rw [←hsum,Finset.sum_insert (by simpa using hxy),Finset.sum_singleton]

end A2HalfBridge
end


/-! Verified development module: A2HalfAction -/
section
open Matrix BigOperators
open OMA.S_heisenberg_spin_rings_odd_k_rule
open A2Basis A2Ham A2Hopping A2HalfBridge A2Action
namespace A2HalfAction
lemma cfgHalf_neighbor_sum {L : ℕ} (hL : 2 ≤ L) (p : HalfIndex L) :
    ∑ i, ((cfgHalf p i:ℕ)*(cfgHalf p (finRotate (2*L+1) i):ℕ)) =
      if p.2.val+1=1 then 1 else 0 := by
  simp only [cfgHalf_val]
  simp_rw [finRotate_apply,map_add,map_one]
  calc
    _ = ∑ k : Ring L, configuration L p.1 p.2.succ k * configuration L p.1 p.2.succ (k+1) :=
      Equiv.sum_comp (ZMod.finEquiv (2*L+1)).toEquiv
        (fun k => configuration L p.1 p.2.succ k * configuration L p.1 p.2.succ (k+1))
    _ = _ := neighbor_occupation L hL (p.1,p.2.succ)

lemma forward_half {L : ℕ} (hL : 2 ≤ L) (x y : Ring L) (hxy : x ≠ y)
    (v : (Sites L  →  Fin 2)  →  ℂ) :
    (∑ i, hopTerm (halfOccupation x y hxy) i (finRotate (2*L+1) i) v) =
      halfHopPair x y (x+1) v + halfHopPair y x (y+1) v := by
  let e := ZMod.finEquiv (2*L+1)
  have hnext (i : Sites L) : e (finRotate (2*L+1) i)=e i+1 := by
    simp [e,finRotate_apply,map_add]
  have hre : (∑ i, hopTerm (halfOccupation x y hxy) i (finRotate (2*L+1) i) v) =
      ∑ k : Ring L, hopTerm (halfOccupation x y hxy) (e.symm k) (e.symm (k+1)) v := by
    rw [← Equiv.sum_comp e.toEquiv]
    apply Finset.sum_congr rfl
    intro i _
    change _ = hopTerm _ (e.symm (e i)) (e.symm (e i+1)) v
    rw [← hnext,RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply]
  rw [hre,sum_hops_half x y hxy (fun k=>k+1) (ring_plus_ne L hL)]

lemma backward_half {L : ℕ} (hL : 2 ≤ L) (x y : Ring L) (hxy : x ≠ y)
    (v : (Sites L  →  Fin 2)  →  ℂ) :
    (∑ i, hopTerm (halfOccupation x y hxy) (finRotate (2*L+1) i) i v) =
      halfHopPair x y (x-1) v + halfHopPair y x (y-1) v := by
  let e := ZMod.finEquiv (2*L+1)
  let rot := finRotate (2*L+1)
  have hprev (i : Sites L) : e (rot.symm i)=e i-1 := by
    simp [e,rot,finRotate_symm_apply,map_sub]
  have hfirst : (∑ i, hopTerm (halfOccupation x y hxy) (rot i) i v) =
      ∑ i, hopTerm (halfOccupation x y hxy) i (rot.symm i) v := by
    rw [← Equiv.sum_comp rot.symm]
    simp
  have hre : (∑ i, hopTerm (halfOccupation x y hxy) i (rot.symm i) v) =
      ∑ k : Ring L, hopTerm (halfOccupation x y hxy) (e.symm k) (e.symm (k-1)) v := by
    rw [← Equiv.sum_comp e.toEquiv]
    apply Finset.sum_congr rfl
    intro i _
    change _ = hopTerm _ (e.symm (e i)) (e.symm (e i-1)) v
    rw [← hprev,RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply]
  change ∑ i, hopTerm (halfOccupation x y hxy) (rot i) i v = _
  rw [hfirst,hre,sum_hops_half x y hxy (fun k=>k-1) (ring_minus_ne L hL)]

theorem site_row_half {L : ℕ} (hL : 2 ≤ L) (p : HalfIndex L)
    (v : (Sites L  →  Fin 2)  →  ℂ) :
    let x := leftSite L p.1 p.2.succ
    let y := rightSite L p.1 p.2.succ
    (hamiltonian (2*L+1) 2).mulVec v (cfgHalf p) =
    (((2*L+1:ℕ):ℂ)/4-2+(if p.2.val+1=1 then 1 else 0))*v (cfgHalf p) +
    (2:ℂ)⁻¹*(halfHopPair x y (x+1) v+halfHopPair y x (y+1) v+
      (halfHopPair x y (x-1) v+halfHopPair y x (y-1) v)) := by
  dsimp only
  rw [hamiltonian_action (by omega) _ v (cfgHalf_sum p),cfgHalf_neighbor_sum hL p]
  push_cast
  simp only [Finset.sum_add_distrib]
  rw [← halfOcc_cfg p,forward_half hL,backward_half hL]
  split_ifs <;> ring

theorem half_shift_action {L : ℕ} (v : HalfIndex L  →  ℂ) (p : HalfIndex L) :
    ((shift (2*L+1) 2).mulVec (insertHalf v)) (cfgHalf p)=v (p.1-1,p.2) := by
  rw [OMA.R_heisenberg_spin_rings_odd_k_rule_R1.shift_action]
  have hc : cfgHalf (p.1-1,p.2) ∘ (finRotate (2*L+1)).symm=cfgHalf p := by
    rw [cfgHalf_shift]; simp
  rw [← hc]
  have hh : (cfgHalf (p.1-1,p.2) ∘ ⇑(finRotate (2*L+1)).symm) ∘ ⇑(finRotate (2*L+1)) =
      cfgHalf (p.1-1,p.2) := by funext i; simp [Function.comp_apply]
  rw [hh,insertHalf_at]

end A2HalfAction
end


/-! Verified development module: A2HalfNormalized -/
section
open Matrix BigOperators
open A2FourierBlock A2Comparison A2HalfJac A2HalfComplex A2Normalized
namespace A2HalfNormalized

private noncomputable def extendHalfC {L : ℕ} (v : Fin L  →  ℂ) (i : ℕ) : ℂ :=
  if hi : 1  ≤  i  ∧  i  ≤  L then v ⟨i-1,by omega⟩ else 0

lemma extendHalfC_at {L : ℕ} (v : Fin L  →  ℂ) (i : Fin L) :
    extendHalfC v (i.val+1)=v i := by simp [extendHalfC,show i.val+1 ≤ L by have := i.isLt; omega]

lemma extendHalfC_re {L : ℕ} (v : Fin L  →  ℂ) (i : ℕ) :
    (extendHalfC v i).re=extendHalf (fun j=>(v j).re) i := by
  unfold extendHalfC extendHalf; split_ifs <;> simp

lemma extendHalfC_im {L : ℕ} (v : Fin L  →  ℂ) (i : ℕ) :
    (extendHalfC v i).im=extendHalf (fun j=>(v j).im) i := by
  unfold extendHalfC extendHalf; split_ifs <;> simp

lemma raw_half_real (L : ℕ) (c : ℝ) (v : ℕ  →  ℝ) (r : ℕ) :
    rawBlock L (1/2) c (fun i => (v i:ℂ)) r =
      (act L 0 1 (-c) c v r:ℝ) := by
  unfold rawBlock act weight bond
  split_ifs <;> push_cast <;> norm_num <;> ring <;> simp

lemma half_Jac_re {L : ℕ} (t e : ℝ) (v : Fin L → ℂ) (r : Fin L) :
    ((cJacHalf L t e *ᵥ v) r).re=
      (jacHalf L t e *ᵥ (fun i=>(v i).re)) r := by
  simp [cJacHalf,Matrix.mulVec,dotProduct,Complex.re_sum,Complex.mul_re]

lemma half_Jac_im {L : ℕ} (t e : ℝ) (v : Fin L → ℂ) (r : Fin L) :
    ((cJacHalf L t e *ᵥ v) r).im=
      (jacHalf L t e *ᵥ (fun i=>(v i).im)) r := by
  simp [cJacHalf,Matrix.mulVec,dotProduct,Complex.im_sum,Complex.mul_im]

theorem rawBlock_half_complex (L : ℕ) (c : ℝ) (v : Fin L → ℂ) (r : Fin L) :
    rawBlock L (1/2) c (extendHalfC v) (r.val+1) =
      (cJacHalf L (-c) c *ᵥ v) r := by
  apply Complex.ext
  · rw [block_re,raw_half_real,Complex.ofReal_re,half_Jac_re,half_action]
    congr 1
    funext j; exact extendHalfC_re v j
  · rw [block_im,raw_half_real,Complex.ofReal_re,half_Jac_im,half_action]
    congr 1
    funext j; exact extendHalfC_im v j
end A2HalfNormalized
end


/-! Verified development module: A2CenterGeneric -/
section
open Matrix BigOperators ZMod
open OMA.S_heisenberg_spin_rings_odd_k_rule
open OMA.R_heisenberg_spin_rings_odd_k_rule_R1
open A2Basis A2Ham
namespace A2CenterGeneric
lemma char_nonzero (L : ℕ) (k : Ring L) : stdAddChar k ≠ 0 :=
  by exact Circle.coe_ne_zero _

lemma char_inverse (L : ℕ) (k : Ring L) : stdAddChar k * stdAddChar (-k)=1 := by
  rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]

lemma shift_mode {L : ℕ} {ι : Type} (f : Ring L × ι → ℂ) (k : Ring L)
    (h : ∀ c r, f (c-1,r)=stdAddChar (-k)*f (c,r)) :
    ∀ c r, f (c,r)=stdAddChar (c*k)*f (0,r) := by
  intro c r
  have hh : ∀ n : ℕ, f ((n:Ring L),r)=stdAddChar ((n:Ring L)*k)*f (0,r) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have he := h ((n:Ring L)+1) r
      rw [add_sub_cancel_right] at he
      have hn : f ((n:Ring L)+1,r)=stdAddChar k*f ((n:Ring L),r) := by
        rw [he,←mul_assoc,char_inverse,one_mul]
      rw [Nat.cast_succ,hn,ih,add_mul,one_mul,AddChar.map_add_eq_mul]
      ring
  simpa only [ZMod.natCast_zmod_val] using hh c.val

theorem shift_ev_mode {L : ℕ} {ι : Type} (f : Ring L × ι → ℂ) (hf : f≠0) (μ : ℂ)
    (h : ∀ c r, f (c-1,r)=μ*f (c,r)) :
    ∃ k : Ring L, μ=stdAddChar (-k) ∧
      ∀ c r, f (c,r)=stdAddChar (c*k)*f (0,r) := by
  classical
  have hrow : ∃ r : ι, (fun c : Ring L => f (c,r))≠0 := by
    by_contra! hh
    apply hf
    funext p
    exact congrFun (hh p.2) p.1
  obtain ⟨r,hr⟩ := hrow
  let g : Ring L → ℂ := fun c=>f (c,r)
  have hdf : ZMod.dft g≠0 := by
    intro he
    apply hr
    exact ZMod.dft.injective (by simpa using he)
  have hne : ∃ k : Ring L, ZMod.dft g k≠0 := by
    by_contra! hh; exact hdf (funext hh)
  obtain ⟨k,hk⟩ := hne
  have hfun : (fun c => g (c-1))=μ • g := by
    funext c; exact h c r
  have htr := SpinFourier.dft_translate g 1 k
  rw [hfun,_root_.map_smul,Pi.smul_apply,smul_eq_mul,one_mul] at htr
  have hm : μ=stdAddChar (-k) := mul_right_cancel₀ hk htr
  refine ⟨k,hm,shift_mode f k ?_⟩
  simpa [hm] using h

lemma mode_char_shift {L : ℕ} (k c : Ring L) :
    stdAddChar ((c-1)*k)=stdAddChar (-k)*stdAddChar (c*k) := by
  rw [sub_mul,one_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
  ring

lemma pair_mode_nonzero {L : ℕ} {ι : Type} (f : Ring L × ι → ℂ) (hf : f≠0) (k : Ring L)
    (h : ∀ c r, f (c,r)=stdAddChar (c*k)*f (0,r)) :
    (fun r => f (0,r))≠0 := by
  intro he
  apply hf
  funext p
  rw [h]
  have hh := congrFun he p.2
  simp [hh]

end A2CenterGeneric
end


/-! Verified development module: A2SiteSpectral -/
section

open Matrix BigOperators ZMod
open OMA.S_heisenberg_spin_rings_odd_k_rule
open OMA.R_heisenberg_spin_rings_odd_k_rule_R1
open A2Basis A2Ham A2Motion A2Complex A2FourierBlock A2Normalized A2CenterMode
namespace A2SiteSpectral

private noncomputable def constant (L d : ℕ) : ℝ :=
  (2*(L:ℝ)+1)*(sReal d)^2-4*sReal d

lemma s_ge_one {d : ℕ} (hd : 3 ≤ d) : 1 ≤ sReal d := by
  unfold sReal
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  linarith

private noncomputable def radialJac (L d : ℕ) (k : Ring L) :
    Matrix (Fin (L+1)) (Fin (L+1)) ℂ :=
  complexJac L (Real.sqrt (2*(1-1/(2*sReal d)))) (1/(2*sReal d)) (-cval L k) (cval L k)

lemma mode_extend {L : ℕ} (f : PairIndex L  →  ℂ) (k : Ring L)
    (h : ∀ c r, f (c,r)=stdAddChar (c*k)*f (0,r)) :
    extendPair f=mode L k (extendC (fun r => f (0,r))) := by
  funext c r
  unfold extendPair extendC mode
  by_cases hr : r < L+1
  · simp only [dif_pos hr]
    exact h c ⟨r,hr⟩
  · simp [hr]

lemma pair_nonzero {L d : ℕ} (hd : 3 ≤ d) (v : (Sites L  →  Fin d)  →  ℂ)
    (hv : v ∈ sector (2*L+1) d 2) (hne : v ≠ 0) :
    (fun p => v (cfg hd p)) ≠ 0 := by
  intro h
  apply hne
  rw [←insertPair_surj hd v hv,h]
  funext σ
  simp [insertPair]

theorem from_site_eigen {L d : ℕ} (hL : 2 ≤ L) (hd : 3 ≤ d)
    (E : ℝ) (μ : ℂ) (v : (Sites L  →  Fin d) → ℂ)
    (hv : v ∈ sector (2*L+1) d 2) (hne : v ≠ 0)
    (hH : (hamiltonian (2*L+1) d).mulVec v=(E:ℂ) • v)
    (hT : (shift (2*L+1) d).mulVec v=μ • v) :
    ∃ k : Ring L, μ=stdAddChar (-k)  ∧ 
      let w := fun r : Fin (L+1)=>v (cfg hd (0,r))
      w ≠ 0  ∧  radialJac L d k *ᵥ w=(((E-constant L d)/(2*sReal d):ℝ):ℂ) • w := by
  let f : PairIndex L  →  ℂ := fun p=>v (cfg hd p)
  have hfne : f ≠ 0 := pair_nonzero hd v hv hne
  have hins : insertPair hd f=v := insertPair_surj hd v hv
  have hshift : ∀ c r, f (c-1,r)=μ*f (c,r) := by
    intro c r
    have h := congrFun hT (cfg hd (c,r))
    rw [← hins,site_shift_action] at h
    simpa [f,insertPair_at] using h
  obtain ⟨k,hμ,hmode⟩ := shift_ev_mode f hfne μ hshift
  refine ⟨k,hμ, pair_mode_nonzero f hfne k hmode,?_⟩
  let w : Fin (L+1)  →  ℂ := fun r=>v (cfg hd (0,r))
  have hm : extendPair f=mode L k (extendC w) := mode_extend f k hmode
  funext r
  have hh := congrFun hH (cfg hd (0,r))
  rw [← hins,pairAction_exact hL hd f 0 r,hm,pair_fourier,rawBlock_complex_scaled L (sReal d) _ (s_ge_one hd)] at hh
  simp only [zero_mul,AddChar.map_zero_eq_one,one_mul,insertPair_at,Pi.smul_apply,smul_eq_mul] at hh
  have hconst : (((2*L+1:ℕ):ℂ)*(sReal d:ℂ)^2-4*(sReal d:ℂ))=(constant L d:ℂ) := by
    unfold constant; push_cast; ring
  rw [hconst] at hh
  change (radialJac L d k *ᵥ w) r = (((E-constant L d)/(2*sReal d):ℝ):ℂ)*w r
  have hn : (sReal d:ℂ) ≠ 0 := by exact_mod_cast (show sReal d ≠ 0 by linarith [s_ge_one hd])
  push_cast at hh ⊢
  have hh' : (constant L d:ℂ)*w r + 2*(sReal d:ℂ)*(radialJac L d k *ᵥ w) r = (E:ℂ)*w r := by
    simpa [f,w,radialJac,mul_assoc] using hh
  have hn2 : (2*(sReal d:ℂ))≠0 := mul_ne_zero (by norm_num) hn
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hn2).2
  linear_combination hh'

private noncomputable def liftMode {L d : ℕ} (hd : 3 ≤ d) (k : Ring L) (w : Fin (L+1) → ℂ) :
    (Sites L → Fin d) → ℂ := insertPair hd (fun p => stdAddChar (p.1*k)*w p.2)

lemma liftMode_mem {L d : ℕ} (hd : 3 ≤ d) (k : Ring L) (w : Fin (L+1) → ℂ) :
    liftMode hd k w ∈ sector (2*L+1) d 2 := insertPair_mem hd _

lemma liftMode_ne {L d : ℕ} (hd : 3 ≤ d) (k : Ring L) (w : Fin (L+1) → ℂ)
    (hw : w ≠ 0) : liftMode hd k w ≠ 0 := by
  intro h
  apply hw
  funext r
  have hh := congrFun h (cfg hd (0,r))
  simpa [liftMode,insertPair_at] using hh

lemma liftMode_shift {L d : ℕ} (hd : 3 ≤ d) (k : Ring L) (w : Fin (L+1) → ℂ) :
    (shift (2*L+1) d).mulVec (liftMode hd k w)=stdAddChar (-k) • liftMode hd k w := by
  funext σ
  by_cases h : (∑ i, (σ i:ℕ))=2
  · obtain ⟨p,rfl⟩ := (cfg_sum_iff hd σ).mp h
    simp only [liftMode,site_shift_action,insertPair_at,Pi.smul_apply,smul_eq_mul,mode_char_shift]
    ring
  · rw [(sector_iff _).mp (sector_invariant_T _ (liftMode_mem hd k w)) σ h]
    simp [(sector_iff _).mp (liftMode_mem hd k w) σ h]

theorem liftMode_energy {L d : ℕ} (hL : 2 ≤ L) (hd : 3 ≤ d) (k : Ring L)
    (w : Fin (L+1) → ℂ) (lam : ℝ) (he : radialJac L d k *ᵥ w=(lam:ℂ) • w) :
    (hamiltonian (2*L+1) d).mulVec (liftMode hd k w) =
      ((constant L d+2*sReal d*lam:ℝ):ℂ) • liftMode hd k w := by
  let f : PairIndex L → ℂ := fun p=>stdAddChar (p.1*k)*w p.2
  have hmode : ∀ c r, f (c,r)=stdAddChar (c*k)*f (0,r) := by
    intro c r; simp [f]
  have hm : extendPair f=mode L k (extendC w) := by
    rw [mode_extend f k hmode]
    congr 2
    funext r; simp [f]
  funext σ
  change (hamiltonian (2*L+1) d).mulVec (insertPair hd f) σ = _
  by_cases hσ : (∑ i, (σ i:ℕ))=2
  · obtain ⟨p,rfl⟩ := (cfg_sum_iff hd σ).mp hσ
    rcases p with ⟨c,r⟩
    rw [pairAction_exact hL hd f c r,hm,pair_fourier,rawBlock_complex_scaled L (sReal d) _ (s_ge_one hd)]
    change _ + stdAddChar (c*k)*(((2*sReal d:ℝ):ℂ)*(radialJac L d k *ᵥ w) r) = _
    rw [he]
    simp only [liftMode,insertPair_at,Pi.smul_apply,smul_eq_mul,f,constant]
    push_cast
    ring
  · have hh := (sector_iff _).mp (sector_invariant_H (by omega : 2≤2*L+1) _ (insertPair_mem hd f)) σ hσ
    rw [hh]
    simp [(sector_iff _).mp (liftMode_mem hd k w) σ hσ]

end A2SiteSpectral

end


/-! Verified development module: A2HalfMotion -/
section

open Matrix BigOperators
open OMA.S_heisenberg_spin_rings_odd_k_rule
open A2Basis A2Ham A2HalfBridge A2HalfAction A2Motion A2FourierBlock
namespace A2HalfMotion

private noncomputable def extendHalfPair {L : ℕ} (f : HalfIndex L  →  ℂ) (c : Ring L) (r : ℕ) : ℂ :=
  if hr : 1  ≤  r  ∧  r  ≤  L then f (c,⟨r-1,by omega⟩) else 0

lemma extendHalfPair_at {L : ℕ} (f : HalfIndex L  →  ℂ) (c : Ring L) (r : Fin L) :
    extendHalfPair f c (r.val+1)=f (c,r) := by
  simp [extendHalfPair,show r.val+1  ≤  L by have := r.isLt; omega]

lemma moved_half_at {L : ℕ} (f : HalfIndex L  →  ℂ) (x y : Ring L) (hxy : x ≠ y)
    (c : Ring L) (r : Fin (L+1)) (hr : 0 < r.val)
    (h : countPair x y=configuration L c r) :
    insertHalf f (halfOccupation x y hxy)=extendHalfPair f c r.val := by
  let q : Fin L := ⟨r.val-1,by have := r.isLt; omega⟩
  have hq : q.succ=r := Fin.ext (by dsimp [q]; omega)
  have he : halfOccupation x y hxy=cfgHalf (c,q) := by
    rw [← halfOcc_cfg (c,q)]
    apply halfOcc_congr
    change countPair x y = configuration L c q.succ
    rw [hq]; exact h
  rw [he,insertHalf_at]
  have hh : q.val+1=r.val := by dsimp [q]; omega
  rw [←hh,extendHalfPair_at]

lemma half_weight (r : ℕ) : weight (1/2) r = if r=0 then 0 else 1/2 := by
  unfold weight
  split_ifs <;> norm_num

theorem half_pairAction_exact {L : ℕ} (hL : 2 ≤ L) (f : HalfIndex L  →  ℂ)
    (c : Ring L) (q : Fin L) :
    (hamiltonian (2*L+1) 2).mulVec (insertHalf f) (cfgHalf (c,q)) =
    (((2*L+1:ℕ):ℂ)/4-2)*f (c,q) +
      pairAction L (1/2) (extendHalfPair f) c (q.val+1) := by
  let r := q.succ
  let x := leftSite L c r
  let y := rightSite L c r
  rw [site_row_half hL (c,q),insertHalf_at]
  change _+(2:ℂ)⁻¹*(halfHopPair x y (x+1) (insertHalf f)+
    halfHopPair y x (y+1) (insertHalf f)+
    (halfHopPair x y (x-1) (insertHalf f)+halfHopPair y x (y-1) (insertHalf f))) = _
  have hin : x+1=y ↔ r.val=1 := left_in_iff L hL c r
  have hin' : y-1=x ↔ r.val=1 := right_in_iff L hL c r
  have hout : x-1 ≠ y := left_out_ne L hL c r
  have hout' : y+1 ≠ x := right_out_ne L hL c r
  have hrpos : 0 < r.val := by dsimp [r]; omega
  have hv : r.val=q.val+1 := rfl
  unfold pairAction halfHopPair
  simp only [half_weight]
  rw [extendHalfPair_at]
  simp only [dif_pos hout,dif_pos hout']
  by_cases hr1 : r.val=1
  · have hlt : r.val < L := by omega
    have hnl : ¬x+1 ≠ y := by simp [hin.mpr hr1]
    have hnr : ¬y-1 ≠ x := by simp [hin'.mpr hr1]
    rw [dif_neg hnl,dif_neg hnr]
    have hol := moved_half_at f (x-1) y hout (c-half L) ⟨r.val+1,by omega⟩ (by change 0 < r.val+1; omega) (outward_left L c r hlt)
    have hor : insertHalf f (halfOccupation (y+1) x hout') =
        extendHalfPair f (c+half L) (r.val+1) := by
      rw [halfOcc_comm (y+1) x hout']
      exact moved_half_at f x (y+1) (Ne.symm hout') (c+half L) ⟨r.val+1,by omega⟩ (by change 0 < r.val+1; omega) (outward_right L c r hlt)
    rw [hol,hor]
    simp [←hv,hr1,show L ≠ 1 by omega,show 1 ≠ L by omega,half_weight]
    ring
  · have hnl : x+1 ≠ y := fun h=>hr1 (hin.mp h)
    have hnr : y-1 ≠ x := fun h=>hr1 (hin'.mp h)
    rw [dif_pos hnl,dif_pos hnr]
    have hil := moved_half_at f (x+1) y hnl (c+half L) ⟨r.val-1,by omega⟩ (by change 0 < r.val-1; omega) (inward_left L c r hrpos)
    have hir : insertHalf f (halfOccupation (y-1) x hnr)=extendHalfPair f (c-half L) (r.val-1) := by
      rw [halfOcc_comm (y-1) x hnr]
      exact moved_half_at f x (y-1) (Ne.symm hnr) (c-half L) ⟨r.val-1,by omega⟩ (by change 0 < r.val-1; omega) (inward_right L c r hrpos)
    rw [hil,hir]
    by_cases hre : r.val=L
    · have hr' : r=⟨L,by omega⟩ := Fin.ext hre
      have hol : insertHalf f (halfOccupation (x-1) y hout)=extendHalfPair f (c-half L) L := by
        apply moved_half_at f _ _ _ _ ⟨L,by omega⟩ (by omega)
        dsimp [x,y]; rw [hr']; exact outward_left_end L c
      have hor : insertHalf f (halfOccupation (y+1) x hout')=extendHalfPair f (c+half L) L := by
        rw [halfOcc_comm (y+1) x hout']
        apply moved_half_at f _ _ _ _ ⟨L,by omega⟩ (by omega)
        dsimp [x,y]; rw [hr']; exact outward_right_end L c
      rw [hol,hor]
      simp [←hv,hre,show L ≠ 0 by omega,show L ≠ 1 by omega,show 1 ≠ L by omega,half_weight,show L-1 ≠ 0 by omega]
      ring
    · have hlt : r.val < L := by have := r.isLt; omega
      have hol := moved_half_at f (x-1) y hout (c-half L) ⟨r.val+1,by omega⟩ (by change 0 < r.val+1; omega) (outward_left L c r hlt)
      have hor : insertHalf f (halfOccupation (y+1) x hout')=extendHalfPair f (c+half L) (r.val+1) := by
        rw [halfOcc_comm (y+1) x hout']
        exact moved_half_at f x (y+1) (Ne.symm hout') (c+half L) ⟨r.val+1,by omega⟩ (by change 0 < r.val+1; omega) (outward_right L c r hlt)
      rw [hol,hor]
      simp [←hv,hre,hr1,show r.val ≠ 0 by omega,half_weight,show r.val-1 ≠ 0 by omega]
      ring

end A2HalfMotion
end


/-! Verified development module: A2HalfSiteSpectral -/
section

open Matrix BigOperators ZMod
open OMA.S_heisenberg_spin_rings_odd_k_rule
open OMA.R_heisenberg_spin_rings_odd_k_rule_R1
open A2Basis A2Ham A2HalfMotion A2HalfAction A2HalfComplex A2FourierBlock A2HalfNormalized A2CenterGeneric
namespace A2HalfSiteSpectral

private noncomputable def halfConstant (L : ℕ) : ℝ := (2*(L:ℝ)+1)/4-2
private noncomputable def halfRadial (L : ℕ) (k : Ring L) : Matrix (Fin L) (Fin L) ℂ :=
  cJacHalf L (-cval L k) (cval L k)

lemma half_mode_extend {L : ℕ} (f : HalfIndex L  →  ℂ) (k : Ring L)
    (h : ∀ c r, f (c,r)=stdAddChar (c*k)*f (0,r)) :
    extendHalfPair f=mode L k (extendHalfC (fun r=>f (0,r))) := by
  funext c r
  unfold extendHalfPair extendHalfC mode
  by_cases hr : 1 ≤ r  ∧  r ≤ L
  · simp only [dif_pos hr]
    exact h c ⟨r-1,by omega⟩
  · simp [hr]

lemma half_pair_nonzero {L : ℕ} (v : (Sites L  →  Fin 2)  →  ℂ)
    (hv : v ∈ sector (2*L+1) 2 2) (hne : v ≠ 0) :
    (fun p=>v (cfgHalf p)) ≠ 0 := by
  intro h; apply hne
  rw [←insertHalf_surj v hv,h]
  funext σ; simp [insertHalf]

theorem from_half_site_eigen {L : ℕ} (hL : 2 ≤ L) (E : ℝ) (μ : ℂ)
    (v : (Sites L  →  Fin 2)  →  ℂ) (hv : v ∈ sector (2*L+1) 2 2) (hne : v ≠ 0)
    (hH : (hamiltonian (2*L+1) 2).mulVec v=(E:ℂ) • v)
    (hT : (shift (2*L+1) 2).mulVec v=μ • v) :
    ∃ k : Ring L, μ=stdAddChar (-k)  ∧ 
      let w := fun r : Fin L=>v (cfgHalf (0,r))
      w ≠ 0  ∧  halfRadial L k *ᵥ w=((E-halfConstant L:ℝ):ℂ) • w := by
  let f : HalfIndex L  →  ℂ := fun p=>v (cfgHalf p)
  have hfne : f ≠ 0 := half_pair_nonzero v hv hne
  have hins : insertHalf f=v := insertHalf_surj v hv
  have hshift : ∀ c r, f (c-1,r)=μ*f (c,r) := by
    intro c r
    have h := congrFun hT (cfgHalf (c,r))
    rw [← hins,half_shift_action] at h
    simpa [f,insertHalf_at] using h
  obtain ⟨k,hμ,hmode⟩ := shift_ev_mode f hfne μ hshift
  refine ⟨k,hμ,pair_mode_nonzero f hfne k hmode,?_⟩
  let w : Fin L  →  ℂ := fun r=>v (cfgHalf (0,r))
  have hm : extendHalfPair f=mode L k (extendHalfC w) := half_mode_extend f k hmode
  funext r
  have hh := congrFun hH (cfgHalf (0,r))
  rw [←hins,half_pairAction_exact hL f 0 r,hm,pair_fourier,rawBlock_half_complex] at hh
  simp only [zero_mul,AddChar.map_zero_eq_one,one_mul,insertHalf_at,Pi.smul_apply,smul_eq_mul] at hh
  have hconst : (((2*L+1:ℕ):ℂ)/4-2)=(halfConstant L:ℂ) := by unfold halfConstant; push_cast; ring
  rw [hconst] at hh
  change (halfRadial L k *ᵥ w) r=((E-halfConstant L:ℝ):ℂ)*w r
  push_cast at hh ⊢
  dsimp [f,w,halfRadial] at hh ⊢
  linear_combination hh

private noncomputable def halfLiftMode {L : ℕ} (k : Ring L) (w : Fin L  →  ℂ) :
    (Sites L  →  Fin 2)  →  ℂ := insertHalf (fun p=>stdAddChar (p.1*k)*w p.2)

lemma halfLift_mem {L : ℕ} (k : Ring L) (w : Fin L → ℂ) :
    halfLiftMode k w ∈ sector (2*L+1) 2 2 := insertHalf_mem _

lemma halfLift_ne {L : ℕ} (k : Ring L) (w : Fin L → ℂ) (hw : w ≠ 0) :
    halfLiftMode k w ≠ 0 := by
  intro h; apply hw
  funext r
  have hh := congrFun h (cfgHalf (0,r))
  simpa [halfLiftMode,insertHalf_at] using hh

lemma halfLift_shift {L : ℕ} (k : Ring L) (w : Fin L → ℂ) :
    (shift (2*L+1) 2).mulVec (halfLiftMode k w)=stdAddChar (-k) • halfLiftMode k w := by
  funext σ
  by_cases h : (∑ i, (σ i:ℕ))=2
  · obtain ⟨p,rfl⟩ := (cfgHalf_sum_iff σ).mp h
    simp only [halfLiftMode,half_shift_action,insertHalf_at,Pi.smul_apply,smul_eq_mul,mode_char_shift]
    ring
  · rw [(sector_iff _).mp (sector_invariant_T _ (halfLift_mem k w)) σ h]
    simp [(sector_iff _).mp (halfLift_mem k w) σ h]

theorem halfLift_energy {L : ℕ} (hL : 2 ≤ L) (k : Ring L) (w : Fin L → ℂ)
    (lam : ℝ) (he : halfRadial L k *ᵥ w=(lam:ℂ) • w) :
    (hamiltonian (2*L+1) 2).mulVec (halfLiftMode k w)=
      ((halfConstant L+lam:ℝ):ℂ) • halfLiftMode k w := by
  let f : HalfIndex L  →  ℂ := fun p=>stdAddChar (p.1*k)*w p.2
  have hmode : ∀ c r, f (c,r)=stdAddChar (c*k)*f (0,r) := by intro c r; simp [f]
  have hm : extendHalfPair f=mode L k (extendHalfC w) := by
    rw [half_mode_extend f k hmode]
    congr 2
    funext r; simp [f]
  funext σ
  change (hamiltonian (2*L+1) 2).mulVec (insertHalf f) σ = _
  by_cases hσ : (∑ i, (σ i:ℕ))=2
  · obtain ⟨p,rfl⟩ := (cfgHalf_sum_iff σ).mp hσ
    rcases p with ⟨c,r⟩
    rw [half_pairAction_exact hL f c r,hm,pair_fourier,rawBlock_half_complex]
    change _+stdAddChar (c*k)*(halfRadial L k *ᵥ w) r=_
    rw [he]
    simp only [halfLiftMode,insertHalf_at,Pi.smul_apply,smul_eq_mul,f,halfConstant]
    push_cast; ring
  · have hh := (sector_iff _).mp (sector_invariant_H (by omega : 2 ≤ 2*L+1) _ (insertHalf_mem f)) σ hσ
    rw [hh]; simp [(sector_iff _).mp (halfLift_mem k w) σ hσ]
end A2HalfSiteSpectral
end


/-! Verified development module: A2LargeSpin -/
section

open Matrix BigOperators ZMod
open OMA.S_heisenberg_spin_rings_odd_k_rule
open A2Basis A2Ham A2Motion A2Complex A2FourierBlock A2SiteSpectral
open A2Momentum A2Spectral
namespace A2LargeSpin

private noncomputable def eigBlock (L d : ℕ) (E : ℝ) (μ : ℂ) :
    Submodule ℂ ((Sites L  →  Fin d)  →  ℂ) :=
  lowestSpace (2*L+1) d 2 E ⊓ Module.End.eigenspace
    (Matrix.toLin' (shift (2*L+1) d)) μ

lemma stdchar_inj (L : ℕ) : Function.Injective (stdAddChar (N:=2*L+1)) := by
  intro i j h
  exact ZMod.injective_toCircle (Subtype.ext h)

lemma simple_block {L d : ℕ} (hL : 2 ≤ L) (hd : 3 ≤ d)
    (E : ℝ) (k : Ring L) (hk : k=1 ∨ k= -1)
    (hpos : 0 < Real.sqrt (2*(1-1/(2*sReal d))))
    (hnonempty : eigBlock L d E (stdAddChar (-k))  ≠  ⊥) :
    Module.finrank ℂ (eigBlock L d E (stdAddChar (-k))) = 1 := by
  let B := eigBlock L d E (stdAddChar (-k))
  let ev : B  →ₗ[ℂ] ℂ := {
    toFun := fun v=>v.val (cfg hd (0,0))
    map_add' := by intro v w; rfl
    map_smul' := by intro c v; rfl }
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot]
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hz : v.val (cfg hd (0,0))=0 := hv
    apply Subtype.ext
    by_contra hne
    have hmem := v.property
    have hH := Module.End.mem_eigenspace_iff.mp hmem.1.2
    have hT := Module.End.mem_eigenspace_iff.mp hmem.2
    obtain ⟨k',hμ,hw,he⟩ := from_site_eigen hL hd E (stdAddChar (-k)) v.val hmem.1.1 hne hH hT
    have hk' : k'=k := by
      have hh := stdchar_inj L hμ
      exact neg_injective hh.symm
    subst k'
    have ht : 0 < Real.cos (Real.pi/(2*L+1:ℕ)) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · have hp : 0 < Real.pi/(2*L+1:ℕ) := by positivity
        linarith [Real.pi_pos]
      · have hn : 0 < ((2*L+1:ℕ):ℝ) := by positivity
        apply (div_lt_iff₀ hn).2
        push_cast
        have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
        nlinarith only [mul_lt_mul_of_pos_left (show (2:ℝ) < 2*(L:ℝ)+1 by linarith) (show 0 < Real.pi/2 by positivity)]
    have hc := (cval_min L hL k).2.mpr hk
    unfold radialJac at he
    rw [hc,neg_neg] at he
    exact hw (complex_eigen_zero_first hL hpos.ne' ht.ne' _ he hz)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hle' : Module.finrank ℂ B ≤ 1 := by simpa using hle
  have hgt : 0 < Module.finrank ℂ B := by
    simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hnonempty)
  change Module.finrank ℂ B=1
  exact Nat.le_antisymm hle' (by omega)

/-- For spin at least one: the two target translation blocks have simple common
    minimum, and every other block has strictly higher energy. -/
theorem two_magnon_blocks_large {L d : ℕ} (hL : 2 ≤ L) (hd : 3 ≤ d) :
    ∃ E : ℝ,
      (∀ k : Ring L, k=1 ∨ k= -1  →  Module.finrank ℂ (eigBlock L d E (stdAddChar (-k)))=1)  ∧ 
      (∀ e : ℝ, ∀ μ : ℂ, eigBlock L d e μ ≠ ⊥  → 
        E ≤ e  ∧  (μ ≠ stdAddChar (-1:Ring L)  →  μ ≠ stdAddChar (1:Ring L)  →  E < e)) := by
  let s := sReal d
  let u := 1/(2*s)
  let b := Real.sqrt (2*(1-u))
  have hs : 1 ≤ s := s_ge_one hd
  have h2s : 0 < 2*s := by linarith
  have hu : 0 < u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    dsimp [u]; apply (div_lt_iff₀ h2s).2; linarith
  have hb : 0 < b := by
    dsimp [b]; apply Real.sqrt_pos.2; linarith
  have hb2 : b*b=2*(1-u) := by
    dsimp [b]; exact Real.mul_self_sqrt (by linarith)
  obtain ⟨EA,hEA,⟨w,hw,hew⟩,hbound⟩ := all_mode_bound hL hb hu hu1 hb2
  let E := constant L d+2*s*EA
  refine ⟨E,?_,?_⟩
  · intro k hk
    have hc := (cval_min L hL k).2.mpr hk
    have he : radialJac L d k *ᵥ w=(EA:ℂ) • w := by
      unfold radialJac; rw [hc,neg_neg]; exact hew
    have hne : eigBlock L d E (stdAddChar (-k))  ≠  ⊥ := by
      apply (Submodule.ne_bot_iff _).mpr
      refine ⟨liftMode hd k w,?_,liftMode_ne hd k w hw⟩
      refine ⟨⟨liftMode_mem hd k w,Module.End.mem_eigenspace_iff.mpr (liftMode_energy hL hd k w EA he)⟩,
        Module.End.mem_eigenspace_iff.mpr (liftMode_shift hd k w)⟩
    exact simple_block hL hd E k hk hb hne
  · intro e μ he
    obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).mp he
    obtain ⟨k,hμ,hw',he'⟩ := from_site_eigen hL hd e μ v hv.1.1 hne
      (Module.End.mem_eigenspace_iff.mp hv.1.2) (Module.End.mem_eigenspace_iff.mp hv.2)
    have hh := hbound k ((e-constant L d)/(2*s)) _ hw' he'
    refine ⟨?_,?_⟩
    · have h := (le_div_iff₀ h2s).mp hh.1
      dsimp [E]; linarith
    · intro h1 h2
      have hk1 : k ≠ 1 := fun h=>h1 (by simpa [h] using hμ)
      have hk2 : k ≠  -1 := fun h=>h2 (by simpa [h] using hμ)
      have h := (lt_div_iff₀ h2s).mp (hh.2 hk1 hk2)
      dsimp [E]; linarith

end A2LargeSpin
end


/-! Verified development module: A2SmallSpin -/
section

open Matrix BigOperators ZMod
open OMA.S_heisenberg_spin_rings_odd_k_rule
open A2Basis A2Ham A2HalfMotion A2HalfComplex A2FourierBlock A2HalfSiteSpectral
open A2Momentum A2HalfSpectral
namespace A2SmallSpin

private noncomputable def eigBlock (L : ℕ) (E : ℝ) (μ : ℂ) :
    Submodule ℂ ((Sites L  →  Fin 2)  →  ℂ) :=
  lowestSpace (2*L+1) 2 2 E ⊓ Module.End.eigenspace
    (Matrix.toLin' (shift (2*L+1) 2)) μ

lemma stdchar_inj (L : ℕ) : Function.Injective (stdAddChar (N:=2*L+1)) := by
  intro i j h
  exact ZMod.injective_toCircle (Subtype.ext h)

lemma simple_block {L : ℕ} (hL : 2 ≤ L)
    (E : ℝ) (k : Ring L) (hk : k=1 ∨ k= -1)
    (hnonempty : eigBlock L E (stdAddChar (-k))  ≠  ⊥) :
    Module.finrank ℂ (eigBlock L E (stdAddChar (-k))) = 1 := by
  let B := eigBlock L E (stdAddChar (-k))
  let ev : B  →ₗ[ℂ] ℂ := {
    toFun := fun v=>v.val (cfgHalf (0,⟨0,by omega⟩))
    map_add' := by intro v w; rfl
    map_smul' := by intro c v; rfl }
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot]
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hz : v.val (cfgHalf (0,⟨0,by omega⟩))=0 := hv
    apply Subtype.ext
    by_contra hne
    have hmem := v.property
    have hH := Module.End.mem_eigenspace_iff.mp hmem.1.2
    have hT := Module.End.mem_eigenspace_iff.mp hmem.2
    obtain ⟨k',hμ,hw,he⟩ := from_half_site_eigen hL E (stdAddChar (-k)) v.val hmem.1.1 hne hH hT
    have hk' : k'=k := by
      have hh := stdchar_inj L hμ
      exact neg_injective hh.symm
    subst k'
    have ht : 0 < Real.cos (Real.pi/(2*L+1:ℕ)) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · have hp : 0 < Real.pi/(2*L+1:ℕ) := by positivity
        linarith [Real.pi_pos]
      · have hn : 0 < ((2*L+1:ℕ):ℝ) := by positivity
        apply (div_lt_iff₀ hn).2
        push_cast
        have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
        nlinarith only [mul_lt_mul_of_pos_left (show (2:ℝ) < 2*(L:ℝ)+1 by linarith) (show 0 < Real.pi/2 by positivity)]
    have hc := (cval_min L hL k).2.mpr hk
    unfold halfRadial at he
    rw [hc,neg_neg] at he
    exact hw (complex_zero_first_half hL ht.ne' _ he hz)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hle' : Module.finrank ℂ B ≤ 1 := by simpa using hle
  have hgt : 0 < Module.finrank ℂ B := by
    simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hnonempty)
  change Module.finrank ℂ B=1
  exact Nat.le_antisymm hle' (by omega)

/-- For spin one-half: the two target translation blocks have simple common
    minimum, and every other block has strictly higher energy. -/
theorem two_magnon_blocks_half {L : ℕ} (hL : 2 ≤ L) :
    ∃ E : ℝ,
      (∀ k : Ring L, k=1 ∨ k= -1  →  Module.finrank ℂ (eigBlock L E (stdAddChar (-k)))=1)  ∧ 
      (∀ e : ℝ, ∀ μ : ℂ, eigBlock L e μ ≠ ⊥  → 
        E ≤ e  ∧  (μ ≠ stdAddChar (-1:Ring L)  →  μ ≠ stdAddChar (1:Ring L)  →  E < e)) := by
  obtain ⟨EA,hEA,⟨w,hw,hew⟩,hbound⟩ := all_half_mode_bound hL
  let E := halfConstant L+EA
  refine ⟨E,?_,?_⟩
  · intro k hk
    have hc := (cval_min L hL k).2.mpr hk
    have he : halfRadial L k *ᵥ w=(EA:ℂ) • w := by
      unfold halfRadial; rw [hc,neg_neg]; exact hew
    have hne : eigBlock L E (stdAddChar (-k))  ≠  ⊥ := by
      apply (Submodule.ne_bot_iff _).mpr
      refine ⟨halfLiftMode k w,?_,halfLift_ne k w hw⟩
      refine ⟨⟨halfLift_mem k w,Module.End.mem_eigenspace_iff.mpr (halfLift_energy hL k w EA he)⟩,
        Module.End.mem_eigenspace_iff.mpr (halfLift_shift k w)⟩
    exact simple_block hL E k hk hne
  · intro e μ he
    obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).mp he
    obtain ⟨k,hμ,hw',he'⟩ := from_half_site_eigen hL e μ v hv.1.1 hne
      (Module.End.mem_eigenspace_iff.mp hv.1.2) (Module.End.mem_eigenspace_iff.mp hv.2)
    have hh := hbound k (e-halfConstant L) _ hw' he'
    refine ⟨?_,?_⟩
    · have h := hh.1
      dsimp [E]; linarith
    · intro h1 h2
      have hk1 : k ≠ 1 := fun h=>h1 (by simpa [h] using hμ)
      have hk2 : k ≠  -1 := fun h=>h2 (by simpa [h] using hμ)
      have h := hh.2 hk1 hk2
      dsimp [E]; linarith

end A2SmallSpin
end


/-! Verified development module: A2DirectCore -/
section
open Matrix BigOperators Submodule Module
open OMA.S_heisenberg_spin_rings_odd_k_rule
open OMA.R_heisenberg_spin_rings_odd_k_rule_R1
namespace A2DirectCore



private noncomputable def phase (N : ℕ) (q : ℤ) : ℂ := Complex.exp (2*Real.pi*Complex.I*(q:ℂ)/(N:ℂ))
private noncomputable def block (N d a : ℕ) (E : ℝ) (μ : ℂ) : Submodule ℂ ((Fin N → Fin d) → ℂ) :=
  lowestSpace N d a E ⊓ Module.End.eigenspace (Matrix.toLin' (shift N d)) μ

private theorem lowestSpace_invariant_T {N d a : ℕ} (hN : 2  ≤  N) (E : ℝ)
    (v : (Fin N → Fin d) → ℂ) (hv : v  ∈  lowestSpace N d a E) :
    (shift N d).mulVec v  ∈  lowestSpace N d a E := by
  refine ⟨sector_invariant_T v hv.1,?_⟩
  have he : (hamiltonian N d).mulVec v = (E : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv.2
  apply Module.End.mem_eigenspace_iff.mpr
  change (hamiltonian N d).mulVec ((shift N d).mulVec v) = _
  rw [commute_shift hN,he,Matrix.mulVec_smul]

private noncomputable def Tenergy {N d a : ℕ} (hN : 2  ≤  N) (E : ℝ) :
    Module.End ℂ (lowestSpace N d a E) :=
  (Matrix.toLin' (shift N d)).restrict (fun v hv => lowestSpace_invariant_T hN E v hv)

private theorem Tenergy_pow {N d a : ℕ} (hN : 2  ≤  N) (E : ℝ) (n : ℕ)
    (v : lowestSpace N d a E) :
    (((Tenergy hN E) ^ n) v).val = ((Matrix.toLin' (shift N d)) ^ n) v.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    change (Matrix.toLin' (shift N d)) (((Tenergy hN E)^n) v).val = _
    rw [ih]

private theorem Tenergy_semisimple {N d a : ℕ} (hN : 2  ≤  N) (E : ℝ) :
    (Tenergy (d:=d) (a:=a) hN E).IsSemisimple := by
  have hp : (Tenergy (d:=d) (a:=a) hN E)^N = 1 := by
    apply LinearMap.ext; intro v
    apply Subtype.ext
    rw [Tenergy_pow,shift_pow_N hN]
    rfl
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X^N-Polynomial.C (1:ℂ))
  · exact (Polynomial.separable_X_pow_sub_C 1 (by exact_mod_cast (show N  ≠  0 by omega)) one_ne_zero).squarefree
  · simp [hp]

private theorem Tenergy_root {N d a : ℕ} (hN : 2  ≤  N) (E : ℝ) (μ : ℂ)
    (hμ : (Tenergy (d:=d) (a:=a) hN E).HasEigenvalue μ) : μ^N = 1 := by
  obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).mp hμ
  have hv' := Module.End.mem_eigenspace_iff.mp hv
  have hf (n : ℕ) : ((Tenergy hN E)^n) v = μ^n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply,ih,_root_.map_smul,hv',smul_smul,pow_succ]
  have hh := hf N
  have hp := Tenergy_pow hN E N v
  rw [hh,shift_pow_N hN] at hp
  change (μ^N) • v.val = v.val at hp
  apply smul_left_injective ℂ (show v.val  ≠  0 by intro h; apply hne; exact Subtype.ext h)
  simpa using hp

private theorem mode_distinct {N a : ℕ} (hN : 2  ≤  N) (ho : Odd N) (hdiv : ¬N ∣ a) :
    phase N (a*(N+1)/2 : ℕ)  ≠  phase N (-((a*(N+1)/2 : ℕ):ℤ)) := by
  haveI : NeZero N := ⟨by omega⟩
  let q := a*(N+1)/2
  intro h
  have hp : ZMod.stdAddChar (q : ZMod N) = phase N (q : ℤ) := by
    simpa only [Int.cast_natCast,phase] using (ZMod.stdAddChar_coe (N:=N) (q:ℤ))
  have hm : ZMod.stdAddChar (-(q : ZMod N)) = phase N (-(q : ℤ)) := by
    simpa only [Int.cast_neg,Int.cast_natCast,phase] using (ZMod.stdAddChar_coe (N:=N) (-(q:ℤ)))
  have hh : ZMod.stdAddChar (q : ZMod N) = ZMod.stdAddChar (-(q : ZMod N)) := by
    rw [hp,hm]; exact h
  have hinj : Function.Injective (ZMod.stdAddChar (N:=N)) := by
    intro i j h; exact ZMod.injective_toCircle (Subtype.ext h)
  have hq := hinj hh
  have htwo : (q : ZMod N) + (q : ZMod N) = 0 := by
    calc
      (q : ZMod N) + (q : ZMod N) = (q : ZMod N) + (-(q : ZMod N)) := congrArg ((q : ZMod N) + ·) hq
      _ = 0 := add_neg_cancel _
  have hn : 2*q = a*(N+1) := by
    obtain ⟨b,hb⟩ := ho
    have he : N+1 = 2*(b+1) := by omega
    dsimp [q]; rw [he,Nat.mul_left_comm a 2 (b+1),Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have ha : (a : ZMod N) = 0 := by
    have hcast := congrArg (fun n : ℕ => (n : ZMod N)) hn
    push_cast at hcast
    rw [ZMod.natCast_self,zero_add,mul_one] at hcast
    rw [two_mul,htwo] at hcast
    exact hcast.symm
  exact hdiv ((ZMod.natCast_eq_zero_iff a N).mp ha)

private theorem block_mem_equiv {N d a : ℕ} (hN : 2  ≤  N) (E : ℝ) (μ : ℂ)
    (v : lowestSpace N d a E) :
    v  ∈  Module.End.eigenspace (Tenergy hN E) μ ↔ v.val  ∈  block N d a E μ := by
  rw [Module.End.mem_eigenspace_iff]
  change Tenergy hN E v = μ • v ↔ v.val  ∈  lowestSpace N d a E  ∧ 
    v.val  ∈  Module.End.eigenspace (Matrix.toLin' (shift N d)) μ
  rw [and_iff_right v.property,Module.End.mem_eigenspace_iff]
  constructor
  · intro h; exact congrArg Subtype.val h
  · intro h; exact Subtype.ext h

private theorem block_exists_of_level {N d a : ℕ} (hN : 2  ≤  N) (E : ℝ)
    (he : E  ∈  sectorLevels N d a) :
    ∃ μ : ℂ, μ^N = 1  ∧  block N d a E μ  ≠  ⊥ := by
  obtain ⟨v,hv,hne,hHv⟩ := he
  have hv' : v  ∈  lowestSpace N d a E := ⟨hv,Module.End.mem_eigenspace_iff.mpr hHv⟩
  let w : lowestSpace N d a E := ⟨v,hv'⟩
  have hw : w  ≠  0 := fun h => hne (congrArg Subtype.val h)
  let T := Tenergy (d:=d) (a:=a) hN E
  have hs := (Tenergy_semisimple (d:=d) (a:=a) hN E).iSup_eigenspace_eq_top
  by_contra! h
  have hz (μ : ℂ) : Module.End.eigenspace T μ = ⊥ := by
    by_contra hm
    have hr := Tenergy_root (d:=d) (a:=a) hN E μ hm
    have hb := h μ hr
    apply hm
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' := (block_mem_equiv hN E μ x).mp hx
    rw [hb,Submodule.mem_bot] at hx'
    exact Subtype.ext hx'
  apply hw
  have ht : (⊤ : Submodule ℂ (lowestSpace N d a E)) = ⊥ := by rw [← hs]; simp [T,hz]
  have hw' : w  ∈  (⊤ : Submodule ℂ (lowestSpace N d a E)) := Submodule.mem_top
  rwa [ht,Submodule.mem_bot] at hw'

private theorem block_disjoint {N d a : ℕ} (E : ℝ) {μ ν : ℂ} (hne : μ  ≠  ν) :
    Disjoint (block N d a E μ) (block N d a E ν) := by
  rw [Submodule.disjoint_def]
  intro v h1 h2
  have hμ := Module.End.mem_eigenspace_iff.mp h1.2
  have hν := Module.End.mem_eigenspace_iff.mp h2.2
  by_contra hv
  exact hne (smul_left_injective ℂ hv (hμ.symm.trans hν))

private theorem span_expected {N d a : ℕ} (hN : 2  ≤  N) (E : ℝ) (S : Set ℂ)
    (hout : ∀ μ, μ^N = 1 → μ  ∉  S → block N d a E μ = ⊥) :
    lowestSpace N d a E = ⨆ μ  ∈  S, block N d a E μ := by
  let U : Submodule ℂ ((Fin N → Fin d) → ℂ) := ⨆ μ  ∈  S, block N d a E μ
  let T := Tenergy (d:=d) (a:=a) hN E
  have htop := (Tenergy_semisimple (d:=d) (a:=a) hN E).iSup_eigenspace_eq_top
  have hle : ∀ μ : ℂ, Module.End.eigenspace T μ  ≤  U.comap (lowestSpace N d a E).subtype := by
    intro μ v hv
    have hx := (block_mem_equiv hN E μ v).mp hv
    change v.val  ∈  U
    by_cases hm : μ  ∈  S
    · exact (le_iSup_of_le μ (le_iSup_of_le hm le_rfl) : block N d a E μ  ≤  U) hx
    · by_cases hv0 : v = 0
      · subst v; exact U.zero_mem
      · have hev : T.HasEigenvalue μ := (Submodule.ne_bot_iff _).mpr ⟨v,hv,hv0⟩
        have he := hout μ (Tenergy_root hN E μ hev) hm
        rw [he,Submodule.mem_bot] at hx
        rw [hx]; exact U.zero_mem
  apply le_antisymm
  · intro v hv
    have hh : (⊤ : Submodule ℂ (lowestSpace N d a E))  ≤  U.comap (lowestSpace N d a E).subtype := by
      rw [← htop]; exact iSup_le hle
    exact hh (show (⟨v,hv⟩ : lowestSpace N d a E)  ∈  (⊤ : Submodule ℂ (lowestSpace N d a E)) from Submodule.mem_top)
  · exact iSup_le fun μ => iSup_le fun _ => inf_le_left




/-- Use finite-order translation semisimplicity to assemble the original lowest
    eigenspace from two simple blocks with a strict spectral separation. -/
theorem finalize (N d a : ℕ) (hN : 2  ≤  N) (p q : ℂ) (hpq : p ≠ q) (E : ℝ)
    (hp : Module.finrank ℂ (block N d a E p)=1)
    (hq : Module.finrank ℂ (block N d a E q)=1)
    (hb : ∀ e μ, block N d a e μ ≠ ⊥ → E ≤ e  ∧  (μ ≠ p → μ ≠ q → E < e)) :
    IsLeast (sectorLevels N d a) E  ∧  Module.finrank ℂ (lowestSpace N d a E)=2 := by
  have hne : block N d a E p  ≠  ⊥ := by
    intro h; rw [h,finrank_bot] at hp; omega
  obtain ⟨v,hv,hvne⟩ := (Submodule.ne_bot_iff _).mp hne
  have hE : E  ∈  sectorLevels N d a := ⟨v,hv.1.1,hvne,Module.End.mem_eigenspace_iff.mp hv.1.2⟩
  have hleast : IsLeast (sectorLevels N d a) E := ⟨hE,by
    intro e he
    obtain ⟨μ,hμ,hbne⟩ := block_exists_of_level hN e he
    exact (hb e μ hbne).1⟩
  have hout : ∀ μ, μ^N=1 → μ ∉ ({p,q}:Set ℂ) → block N d a E μ=⊥ := by
    intro μ _ hμ
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hμ
    by_contra! h
    exact (lt_irrefl E) ((hb E μ h).2 hμ.1 hμ.2)
  have hspan := span_expected hN E ({p,q}:Set ℂ) hout
  have hs' : lowestSpace N d a E = block N d a E p ⊔ block N d a E q := by
    simpa only [iSup_pair] using hspan
  have hdis := block_disjoint (N:=N) (d:=d) (a:=a) E hpq
  have hfin : Module.finrank ℂ (lowestSpace N d a E)=2 := by
    rw [hs']
    have he := Submodule.finrank_sup_add_finrank_inf_eq (block N d a E p) (block N d a E q)
    rw [hdis.eq_bot,finrank_bot,add_zero,hp,hq] at he
    exact he
  exact ⟨hleast,hfin⟩

lemma phase_plus (L : ℕ) :
    phase (2*L+1) (2*((2*L+1)+1)/2:ℕ) = ZMod.stdAddChar (1:A2Basis.Ring L) := by
  let N := 2*L+1
  have hq : 2*(N+1)/2=N+1 := by omega
  change phase N (2*(N+1)/2:ℕ)=_
  rw [hq]
  have hh := ZMod.stdAddChar_coe (N:=N) ((N+1:ℕ):ℤ)
  rw [Int.cast_natCast,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one] at hh
  exact hh.symm
lemma phase_minus (L : ℕ) :
    phase (2*L+1) (-((2*((2*L+1)+1)/2:ℕ):ℤ)) = ZMod.stdAddChar (-1:A2Basis.Ring L) := by
  let N := 2*L+1
  have hq : 2*(N+1)/2=N+1 := by omega
  change phase N (-((2*(N+1)/2:ℕ):ℤ))=_
  rw [hq]
  have hh := ZMod.stdAddChar_coe (N:=N) (-((N+1:ℕ):ℤ))
  rw [Int.cast_neg,Int.cast_natCast,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one] at hh
  exact hh.symm

lemma phase_distinct (L : ℕ) (hL : 2 ≤ L) :
    ZMod.stdAddChar (-1:A2Basis.Ring L)  ≠  ZMod.stdAddChar (1:A2Basis.Ring L) := by
  rw [←phase_minus,←phase_plus]
  exact Ne.symm (mode_distinct (N:=2*L+1) (a:=2) (by omega) ⟨L,by omega⟩
      (by intro h; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega))

/-- Exact original k-rule at a=2 for spin at least one. -/
theorem two_magnon_large_direct (L d : ℕ) (hL : 2 ≤ L) (hd : 3 ≤ d) :
    ∃ E : ℝ, IsLeast (sectorLevels (2*L+1) d 2) E  ∧ 
      Module.finrank ℂ (lowestSpace (2*L+1) d 2 E)=2  ∧ 
      Module.finrank ℂ (↥(lowestSpace (2*L+1) d 2 E ⊓ shiftSpace (2*L+1) d (2*((2*L+1)+1)/2:ℕ)))=1  ∧ 
      Module.finrank ℂ (↥(lowestSpace (2*L+1) d 2 E ⊓ shiftSpace (2*L+1) d (-((2*((2*L+1)+1)/2:ℕ):ℤ))))=1 := by
  obtain ⟨E,hs,hb⟩ := A2LargeSpin.two_magnon_blocks_large hL hd
  let p := ZMod.stdAddChar (-1:A2Basis.Ring L)
  let q := ZMod.stdAddChar (1:A2Basis.Ring L)
  have hp : Module.finrank ℂ (block (2*L+1) d 2 E p)=1 := hs 1 (Or.inl rfl)
  have hq : Module.finrank ℂ (block (2*L+1) d 2 E q)=1 := by
    have h := hs (-1) (Or.inr rfl)
    rw [show -(-1:A2Basis.Ring L)=1 by ring] at h
    exact h
  have hh := finalize (2*L+1) d 2 (by omega) p q (phase_distinct L hL) E hp hq hb
  refine ⟨E,hh.1,hh.2,?_,?_⟩
  · change Module.finrank ℂ (block (2*L+1) d 2 E (phase (2*L+1) (2*((2*L+1)+1)/2:ℕ)))=1
    rw [phase_plus]; exact hq
  · change Module.finrank ℂ (block (2*L+1) d 2 E (phase (2*L+1) (-((2*((2*L+1)+1)/2:ℕ):ℤ))))=1
    rw [phase_minus]; exact hp

/-- Exact original k-rule at a=2 for spin one-half. -/
theorem two_magnon_half_direct (L : ℕ) (hL : 2 ≤ L) :
    ∃ E : ℝ, IsLeast (sectorLevels (2*L+1) 2 2) E  ∧ 
      Module.finrank ℂ (lowestSpace (2*L+1) 2 2 E)=2  ∧ 
      Module.finrank ℂ (↥(lowestSpace (2*L+1) 2 2 E ⊓ shiftSpace (2*L+1) 2 (2*((2*L+1)+1)/2:ℕ)))=1  ∧ 
      Module.finrank ℂ (↥(lowestSpace (2*L+1) 2 2 E ⊓ shiftSpace (2*L+1) 2 (-((2*((2*L+1)+1)/2:ℕ):ℤ))))=1 := by
  obtain ⟨E,hs,hb⟩ := A2SmallSpin.two_magnon_blocks_half hL
  let p := ZMod.stdAddChar (-1:A2Basis.Ring L)
  let q := ZMod.stdAddChar (1:A2Basis.Ring L)
  have hp : Module.finrank ℂ (block (2*L+1) 2 2 E p)=1 := hs 1 (Or.inl rfl)
  have hq : Module.finrank ℂ (block (2*L+1) 2 2 E q)=1 := by
    have h := hs (-1) (Or.inr rfl)
    rw [show -(-1:A2Basis.Ring L)=1 by ring] at h
    exact h
  have hh := finalize (2*L+1) 2 2 (by omega) p q (phase_distinct L hL) E hp hq hb
  refine ⟨E,hh.1,hh.2,?_,?_⟩
  · change Module.finrank ℂ (block (2*L+1) 2 2 E (phase (2*L+1) (2*((2*L+1)+1)/2:ℕ)))=1
    rw [phase_plus]; exact hq
  · change Module.finrank ℂ (block (2*L+1) 2 2 E (phase (2*L+1) (-((2*((2*L+1)+1)/2:ℕ):ℤ))))=1
    rw [phase_minus]; exact hp

theorem two_magnon_main (N d : ℕ) (hN : 5 ≤ N) (ho : Odd N) (hd : 2 ≤ d) :
    ∃ E : ℝ, IsLeast (sectorLevels N d 2) E  ∧ 
      Module.finrank ℂ (lowestSpace N d 2 E)=2  ∧ 
      Module.finrank ℂ (↥(lowestSpace N d 2 E ⊓ shiftSpace N d (2*(N+1)/2:ℕ)))=1  ∧ 
      Module.finrank ℂ (↥(lowestSpace N d 2 E ⊓ shiftSpace N d (-((2*(N+1)/2:ℕ):ℤ))))=1 := by
  obtain ⟨L,rfl⟩ := ho
  have hl : 2 ≤ L := by omega
  by_cases h : d=2
  · subst d; exact two_magnon_half_direct L hl
  · exact two_magnon_large_direct L d hl (by omega)

end A2DirectCore
end


/-! Verified development module: A2Rest -/
section
open Matrix BigOperators Submodule Module
open OMA.S_heisenberg_spin_rings_odd_k_rule
open A2DirectCore
namespace OMA.R_heisenberg_spin_rings_odd_k_rule_R2


private noncomputable def expected (N a : ℕ) : Set ℂ :=
  if N ∣ a then {1} else {phase N (a*(N+1)/2:ℕ),phase N (-((a*(N+1)/2:ℕ):ℤ))}

lemma no_div_two {N : ℕ} (hN : 5 ≤ N) : ¬N∣2 := by
  intro h
  have := Nat.le_of_dvd (by decide : 0 < 2) h
  omega

lemma expected_two (N : ℕ) (hN : 5 ≤ N) :
    expected N 2={phase N (2*(N+1)/2:ℕ),phase N (-((2*(N+1)/2:ℕ):ℤ))} := by
  simp [expected,no_div_two hN]

lemma block_nonzero_level {N d a : ℕ} {E : ℝ} {μ : ℂ}
    (hb : block N d a E μ ≠ ⊥) : E ∈ sectorLevels N d a := by
  obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).mp hb
  exact ⟨v,hv.1.1,hne,Module.End.mem_eigenspace_iff.mp hv.1.2⟩

lemma nonzero_of_dim_one {N d a : ℕ} {E : ℝ} {μ : ℂ}
    (h : Module.finrank ℂ (block N d a E μ)=1) : block N d a E μ ≠ ⊥ := by
  intro hzero
  rw [hzero,finrank_bot] at h
  omega

lemma phase_pair_distinct {N : ℕ} (hN : 5 ≤ N) (ho : Odd N) :
    phase N (2*(N+1)/2:ℕ) ≠ phase N (-((2*(N+1)/2:ℕ):ℤ)) := by
  obtain ⟨L,rfl⟩ := ho
  have hl : 2 ≤ L := by omega
  rw [phase_plus,phase_minus]
  exact (phase_distinct L hl).symm

/-- In a two-dimensional lowest space with two distinct one-dimensional translation
    blocks, every other translation block is zero. -/
lemma other_block_zero {N d a : ℕ} (E : ℝ) (p q μ : ℂ)
    (hpq : p ≠ q) (hμp : μ ≠ p) (hμq : μ ≠ q)
    (hp : Module.finrank ℂ (block N d a E p)=1)
    (hq : Module.finrank ℂ (block N d a E q)=1)
    (hfin : Module.finrank ℂ (lowestSpace N d a E)=2) :
    block N d a E μ=⊥ := by
  let T : Module.End ℂ ((Fin N → Fin d) → ℂ) := Matrix.toLin' (shift N d)
  let P := block N d a E p
  let Q := block N d a E q
  have hdisT : Disjoint (T.eigenspace p) (T.eigenspace q) := by
    have h := T.eigenspaces_iSupIndep.disjoint_biSup (y:=({q}:Set ℂ)) (x:=p) (by simpa using hpq)
    simpa only [iSup_singleton] using h
  have hdis : Disjoint P Q := Disjoint.mono inf_le_right inf_le_right hdisT
  have hdim : Module.finrank ℂ ↥(P⊔Q)=2 := by
    have hh := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [hdis.eq_bot,finrank_bot,add_zero] at hh
    change Module.finrank ℂ ↥(P⊔Q)=_
    exact hh.trans (by change Module.finrank ℂ (block N d a E p)+Module.finrank ℂ (block N d a E q)=2; rw [hp,hq])
  have hle : P⊔Q ≤ lowestSpace N d a E := sup_le inf_le_left inf_le_left
  have heq : P⊔Q=lowestSpace N d a E := Submodule.eq_of_le_of_finrank_le hle (by rw [hdim,hfin])
  have hdisOther : Disjoint (T.eigenspace μ) (T.eigenspace p⊔T.eigenspace q) := by
    have hm : μ ∉ ({p,q}:Set ℂ) := by simp [hμp,hμq]
    have h := T.eigenspaces_iSupIndep.disjoint_biSup hm
    simpa only [iSup_pair] using h
  have hsub : lowestSpace N d a E ≤ T.eigenspace p⊔T.eigenspace q := by
    rw [←heq]
    exact sup_le_sup inf_le_right inf_le_right
  rw [Submodule.eq_bot_iff]
  intro v hv
  exact (Submodule.disjoint_def.mp hdisOther) v hv.2 (hsub hv.1)

def H1 : Prop :=
  ∀ N d a : ℕ, 5 ≤ N  →  Odd N  →  2 ≤ d  →  3 ≤ a  →  2*a ≤ N*(d-1)  → 
    ∃ E : ℝ, (∀ μ ∈ expected N a, Module.finrank ℂ (block N d a E μ)=1)  ∧ 
      ∀ e < E, ∀ μ ∈ expected N a, block N d a e μ=⊥

def H2 : Prop :=
  ∀ N d a : ℕ, 5 ≤ N  →  Odd N  →  2 ≤ d  →  3 ≤ a  →  2*a ≤ N*(d-1)  → 
    ∀ E : ℝ, (∀ μ ∈ expected N a, Module.finrank ℂ (block N d a E μ)=1)  → 
      (∀ e < E, ∀ μ ∈ expected N a, block N d a e μ=⊥)  → 
      ∀ μ, μ^N=1  →  μ ∉ expected N a  →  ∀ e ≤ E, block N d a e μ=⊥

theorem H1_from_rest (h : H1) : OMA.R_heisenberg_spin_rings_odd_k_rule_R1.OldH1 := by
  intro N d a hN ho hd ha hcap
  change ∃ E : ℝ, (∀ μ ∈ expected N a, Module.finrank ℂ (block N d a E μ)=1)  ∧ 
    ∀ e < E, ∀ μ ∈ expected N a, block N d a e μ=⊥
  by_cases ha2 : a=2
  · subst a
    obtain ⟨E,hE,hfin,hp,hq⟩ := two_magnon_main N d hN ho hd
    refine ⟨E,?_,?_⟩
    · intro μ hμ
      rw [expected_two N hN] at hμ
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hμ
      rcases hμ with h1|h2
      · rw [h1]; exact hp
      · rw [h2]; exact hq
    · intro e he μ hμ
      by_contra! hn
      exact (not_le_of_gt he) (hE.2 (block_nonzero_level hn))
  · exact h N d a hN ho hd (by omega) hcap

theorem H2_from_rest (h : H2) : OMA.R_heisenberg_spin_rings_odd_k_rule_R1.OldH2 := by
  intro N d a hN ho hd ha hcap E hs hlow μ hroot hμ e he
  change block N d a e μ=⊥
  by_cases ha2 : a=2
  · subst a
    obtain ⟨E0,hE0,hfin,hp,hq⟩ := two_magnon_main N d hN ho hd
    let p := phase N (2*(N+1)/2:ℕ)
    let q := phase N (-((2*(N+1)/2:ℕ):ℤ))
    have hp' : Module.finrank ℂ (block N d 2 E0 p)=1 := hp
    have hq' : Module.finrank ℂ (block N d 2 E0 q)=1 := hq
    have hmem : p ∈ expected N 2 := by rw [expected_two N hN]; simp [p]
    have hle : E ≤ E0 := by
      by_contra! hlt
      have hh := hlow E0 hlt p hmem
      exact nonzero_of_dim_one hp' hh
    have hge : E0 ≤ E := hE0.2 (block_nonzero_level (nonzero_of_dim_one (hs p hmem)))
    by_contra! hn
    have he0 : E0 ≤ e := hE0.2 (block_nonzero_level hn)
    have heq : e=E0 := le_antisymm (he.trans hle) he0
    subst e
    change μ ∉ expected N 2 at hμ
    rw [expected_two N hN] at hμ
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hμ
    exact hn (other_block_zero E0 p q μ (phase_pair_distinct hN ho) hμ.1 hμ.2 hp' hq' hfin)
  · exact h N d a hN ho hd (by omega) hcap E hs hlow μ hroot hμ e he

theorem main : H1  →  H2  →  type_of% @OMA.S_heisenberg_spin_rings_odd_k_rule.main := by
  intro h1 h2
  exact OMA.R_heisenberg_spin_rings_odd_k_rule_R1.oldMain (H1_from_rest h1) (H2_from_rest h2)

end OMA.R_heisenberg_spin_rings_odd_k_rule_R2
end
