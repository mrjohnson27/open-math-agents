import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
open scoped BigOperators
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
/-! The nonclosed four-path branch contains a fifth adjacent full center. Either
these five form a closed component, or a sixth adjacent full center exists.
The inherited conclusion is unchanged. The explicit path witnesses allow the
redundant earlier exclusion conditions to be dropped from the two stronger
child statements.
Credit: original problem and upstream reductions; cell-cardinality and
injectivity lemmas adapted from prior public triangular geometry. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
lemma cells_card (v : (ℤ × ℤ × Bool)) : (cellsOf v).card=3 := by
  rcases v with ⟨a,b,s⟩
  cases s <;> (unfold cellsOf; rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp <;> omega)
lemma cell_lower (a b : ℤ) (s : Bool) {z : ℤ × ℤ}
    (hz : z∈cellsOf (a,b,s)) : a≤z.1 ∧ b≤z.2 := by
  cases s <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hz
  all_goals rcases hz with rfl|rfl|rfl <;> simp <;> omega
lemma cells_inj : Function.Injective cellsOf := by
  intro u v e
  rcases u with ⟨a,b,s⟩
  rcases v with ⟨c,d,t⟩
  have ha : (a,b+1)∈cellsOf (a,b,s) := by cases s <;> simp [cellsOf]
  have hb : (a+1,b)∈cellsOf (a,b,s) := by cases s <;> simp [cellsOf]
  have hc : (c,d+1)∈cellsOf (c,d,t) := by cases t <;> simp [cellsOf]
  have hd : (c+1,d)∈cellsOf (c,d,t) := by cases t <;> simp [cellsOf]
  have hca := (cell_lower c d t (e ▸ ha)).1
  have hdb := (cell_lower c d t (e ▸ hb)).2
  have hac := (cell_lower a b s (e.symm ▸ hc)).1
  have hbd := (cell_lower a b s (e.symm ▸ hd)).2
  have E1 : c=a := by omega
  have E2 : d=b := by omega
  subst c d
  cases s <;> cases t
  · rfl
  · have H : (a,b)∈cellsOf (a,b,true) := by simp [cellsOf]
    rw [←e] at H
    simp [cellsOf,Prod.mk.injEq] at H
  · have H : (a,b)∈cellsOf (a,b,true) := by simp [cellsOf]
    rw [e] at H
    simp [cellsOf,Prod.mk.injEq] at H
  · rfl
lemma inter_le_two (u v : (ℤ × ℤ × Bool)) (hne : u≠v) :
    (cellsOf u∩cellsOf v).card≤2 := by
  have hle := Finset.card_le_card (Finset.inter_subset_left :
    cellsOf u∩cellsOf v⊆cellsOf u)
  rw [cells_card] at hle
  by_contra hn
  have he : (cellsOf u∩cellsOf v).card=3 := by omega
  have hu : cellsOf u∩cellsOf v=cellsOf u :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [he,cells_card])
  have hv : cellsOf u∩cellsOf v=cellsOf v :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [he,cells_card])
  exact hne (cells_inj (hu.symm.trans hv))

def H1 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 7 ≤ H.card → (8 ≤ H.card ∨ 27 ≤ (verts H).card) →
    (∃ u v w z p : ℤ × ℤ × Bool,
      cellsOf u⊆H ∧ cellsOf v⊆H ∧ cellsOf w⊆H ∧ cellsOf z⊆H ∧
      u≠w ∧ v≠z ∧ u≠z ∧
      (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧
      (v≠w ∧ (cellsOf v∩cellsOf w).card=2) ∧
      (w≠z ∧ (cellsOf w∩cellsOf z).card=2) ∧
      cellsOf p⊆H ∧ p∉({u,v,w,z}:Finset (ℤ × ℤ × Bool)) ∧
      (∃ a∈({u,v,w,z}:Finset (ℤ × ℤ × Bool)),(cellsOf a∩cellsOf p).card=2) ∧
      ∀ a∈({u,v,w,z,p}:Finset (ℤ × ℤ × Bool)),∀ q:(ℤ × ℤ × Bool),cellsOf q⊆H → q∉({u,v,w,z,p}:Finset (ℤ × ℤ × Bool)) → (cellsOf a∩cellsOf q).card≤1) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

def H2 : Prop :=
  ∀ H : Finset (ℤ × ℤ), IsBenzenoid H → 7 ≤ H.card → (8 ≤ H.card ∨ 27 ≤ (verts H).card) →
    (∃ u v w z p q : ℤ × ℤ × Bool,
      cellsOf u⊆H ∧ cellsOf v⊆H ∧ cellsOf w⊆H ∧ cellsOf z⊆H ∧
      u≠w ∧ v≠z ∧ u≠z ∧
      (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧
      (v≠w ∧ (cellsOf v∩cellsOf w).card=2) ∧
      (w≠z ∧ (cellsOf w∩cellsOf z).card=2) ∧
      cellsOf p⊆H ∧ p∉({u,v,w,z}:Finset (ℤ × ℤ × Bool)) ∧
      (∃ a∈({u,v,w,z}:Finset (ℤ × ℤ × Bool)),(cellsOf a∩cellsOf p).card=2) ∧
      cellsOf q⊆H ∧ q∉({u,v,w,z,p}:Finset (ℤ × ℤ × Bool)) ∧
      ∃ a∈({u,v,w,z,p}:Finset (ℤ × ℤ × Bool)),(cellsOf a∩cellsOf q).card=2) →
    ∀ θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ,
      (∀ u v, θ v u = -θ u v) → (∀ u v, -Real.pi ≤ θ u v ∧ θ u v ≤ Real.pi) →
      traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0)

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 H hB hsize hlarge hm hno hAdj hNM hlargeCore hp θ hθ hbd
  have h5:∃ u v w z p : ℤ × ℤ × Bool,
      cellsOf u⊆H ∧ cellsOf v⊆H ∧ cellsOf w⊆H ∧ cellsOf z⊆H ∧
      u≠w ∧ v≠z ∧ u≠z ∧
      (u≠v ∧ (cellsOf u∩cellsOf v).card=2) ∧
      (v≠w ∧ (cellsOf v∩cellsOf w).card=2) ∧
      (w≠z ∧ (cellsOf w∩cellsOf z).card=2) ∧
      cellsOf p⊆H ∧ p∉({u,v,w,z}:Finset (ℤ × ℤ × Bool)) ∧
      (∃ a∈({u,v,w,z}:Finset (ℤ × ℤ × Bool)),(cellsOf a∩cellsOf p).card=2) := by
    classical
    by_contra hn
    apply hp
    intro u v w z hu hv hw hz huw hvz huz huv hvw hwz
    refine ⟨?_,?_⟩
    · intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl <;> assumption
    · intro a ha p hpf hpn
      by_contra hgt
      have hne:a≠p:=fun he=>hpn (he ▸ ha)
      have hcard:(cellsOf a∩cellsOf p).card=2:=by have hle:=inter_le_two a p hne;omega
      exact hn ⟨u,v,w,z,p,hu,hv,hw,hz,huw,hvz,huz,huv,hvw,hwz,hpf,hpn,a,ha,hcard⟩
  obtain ⟨u,v,w,z,p,hu,hv,hw,hz,huw,hvz,huz,huv,hvw,hwz,hpf,hpn,hpa⟩:=h5
  by_cases hcl:∀ a∈({u,v,w,z,p}:Finset (ℤ × ℤ × Bool)),∀ q:(ℤ × ℤ × Bool),cellsOf q⊆H → q∉({u,v,w,z,p}:Finset (ℤ × ℤ × Bool)) → (cellsOf a∩cellsOf q).card≤1
  · exact h1 H hB hsize hlarge
      ⟨u,v,w,z,p,hu,hv,hw,hz,huw,hvz,huz,huv,hvw,hwz,hpf,hpn,hpa,hcl⟩ θ hθ hbd
  · push_neg at hcl
    obtain ⟨a,ha,q,hq,hqn,hgt⟩:=hcl
    have hne:a≠q:=fun he=>hqn (he ▸ ha)
    have hcard:(cellsOf a∩cellsOf q).card=2:=by have hle:=inter_le_two a q hne;omega
    exact h2 H hB hsize hlarge
      ⟨u,v,w,z,p,q,hu,hv,hw,hz,huw,hvz,huz,huv,hvw,hwz,hpf,hpn,hpa,hq,hqn,a,ha,hcard⟩ θ hθ hbd
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
