import OMAStatements.S_mo_504642
import Mathlib

open OMA.S_mo_504642

def OMA.dirs (b : Bool) : Fin 8 → ℤ × ℤ :=
  if b then ![(-4,-4), (-1,0), (-1,1), (0,-1), (0,1), (1,-1), (1,0), (4,4)] else directions

def OMA.isD (v : ℤ × ℤ) : Bool := decide ((v.1 - v.2) % 5 = 0)

def OMA.nb (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.univ.image fun i => v + OMA.dirs (OMA.isD v) i

def OMA.A0 : Finset (ℤ × ℤ) := {(4,0), (5,1), (3,2), (4,2), (5,2)}

theorem OMA.dirs_inj (b : Bool) : Function.Injective (OMA.dirs b) := by
  cases b <;> decide +kernel

theorem OMA.dirs_ne (b : Bool) (i : Fin 8) : OMA.dirs b i ≠ 0 := by
  revert i; cases b <;> decide +kernel

theorem OMA.dirs_rev (b c : Bool) (i : Fin 8)
    (h : (OMA.dirs b i).1 = (OMA.dirs b i).2 → b = c) :
    OMA.dirs c i.rev = -OMA.dirs b i := by
  revert h i; cases b <;> cases c <;> decide +kernel

theorem OMA.isD_add (v w : ℤ × ℤ) (hw : (w.1 - w.2) % 5 = 0) :
    OMA.isD (v + w) = OMA.isD v := by
  unfold OMA.isD
  rw [decide_eq_decide]
  simp only [Prod.fst_add, Prod.snd_add]
  constructor <;> intro h <;> omega

theorem OMA.mem_nb (u v : ℤ × ℤ) : v ∈ OMA.nb u ↔ ∃ i, u + OMA.dirs (OMA.isD u) i = v := by
  simp [OMA.nb]

theorem OMA.nb_card (v : ℤ × ℤ) : (OMA.nb v).card = 8 ∧ v ∉ OMA.nb v := by
  constructor
  · unfold OMA.nb
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      exact OMA.dirs_inj _ (add_left_cancel h)
  · rw [OMA.mem_nb]
    rintro ⟨i, hi⟩
    exact OMA.dirs_ne _ i (by simpa using hi)

theorem OMA.nb_symm (u v : ℤ × ℤ) (h : v ∈ OMA.nb u) : u ∈ OMA.nb v := by
  rw [OMA.mem_nb] at h ⊢
  obtain ⟨i, rfl⟩ := h
  refine ⟨i.rev, ?_⟩
  rw [OMA.dirs_rev (OMA.isD u) _ i]
  · abel
  · intro he
    rw [OMA.isD_add _ _ (by omega)]

theorem OMA.conn0 (a b : ℤ) : Relation.EqvGen (fun x y => y ∈ OMA.nb x) (0,0) (a,b) := by
  have along (f : ℤ → ℤ × ℤ) (h : ∀ z, f (z+1) ∈ OMA.nb (f z)) (z : ℤ) :
      Relation.EqvGen (fun x y => y ∈ OMA.nb x) (f 0) (f z) := by
    refine Int.induction_on z (.refl _) ?_ ?_
    · exact fun n ih => .trans _ _ _ ih (.rel _ _ (h _))
    · exact fun n ih => .trans _ _ _ ih (.symm _ _ (.rel _ _ (by simpa using h (-↑n-1))))
  refine .trans _ _ _ (along (fun t => (t,0)) ?_ a) (along (fun t => (a,t)) ?_ b)
  · intro z
    refine (OMA.mem_nb _ _).2 ⟨6,?_⟩
    cases OMA.isD (z,0) <;> simp [OMA.dirs,directions]
  · intro z
    refine (OMA.mem_nb _ _).2 ⟨4,?_⟩
    cases OMA.isD (a,z) <;> simp [OMA.dirs,directions]

theorem OMA.pres (w : ℤ × ℤ) (hw : (w.1 - w.2) % 5 = 0) :
    preserves OMA.nb (Equiv.addRight w) := by
  intro v
  have e : (Equiv.addRight w) v = v + w := rfl
  rw [e]
  unfold OMA.nb
  rw [Finset.map_eq_image, Finset.image_image, OMA.isD_add v w hw]
  congr 1
  funext i
  show v + OMA.dirs (OMA.isD v) i + w = v + w + OMA.dirs (OMA.isD v) i
  abel

theorem OMA.pow_apply (k : ℕ) (v : ℤ × ℤ) :
    ((Equiv.addRight ((1,1) : ℤ × ℤ)) ^ k) v = v + ((k:ℤ), (k:ℤ)) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    ext <;> simp <;> ring

theorem OMA.noper (k : ℕ) (hk : 0 < k) :
    OMA.A0.map ((Equiv.addRight ((1,1) : ℤ × ℤ)) ^ k).toEmbedding ≠ OMA.A0 := by
  intro h
  have hs := congrArg (fun s : Finset (ℤ × ℤ) => ∑ p ∈ s, p.1) h
  simp only [Finset.sum_map, Equiv.coe_toEmbedding, OMA.pow_apply, Prod.fst_add] at hs
  rw [Finset.sum_add_distrib, Finset.sum_const] at hs
  have hc : OMA.A0.card = 5 := by decide
  rw [hc] at hs
  simp at hs
  omega

theorem OMA.glider_ok : supportsGlider OMA.nb (Equiv.addRight ((1,1) : ℤ × ℤ)) OMA.A0 := by
  unfold supportsGlider
  refine ⟨by decide, ?_, ?_, OMA.noper⟩
  · decide +kernel
  · decide +kernel

def OMA.reps : Fin 5 → ℤ × ℤ := ![(2,2),(2,1),(3,1),(3,0),(3,-1)]

theorem OMA.vic_pts : ∀ i : Fin 5, OMA.reps i ∈ vicinity OMA.nb OMA.A0 ∧
    (OMA.reps i).1 - (OMA.reps i).2 = i.val := by decide +kernel

theorem OMA.cover (v : ℤ × ℤ) : ∃ (B : Finset (ℤ × ℤ)) (S : (ℤ × ℤ) ≃ (ℤ × ℤ)),
    supportsGlider OMA.nb (Equiv.addRight ((1,1) : ℤ × ℤ)) B ∧ preserves OMA.nb S ∧
      v ∈ (vicinity OMA.nb B).map S.toEmbedding := by
  let i : Fin 5 := ⟨((v.1 - v.2)%5).toNat, by omega⟩
  let p := OMA.reps i
  obtain ⟨hp,hd⟩ := OMA.vic_pts i
  have hpv : ((v-p).1 - (v-p).2)%5 = 0 := by
    simp only [Prod.fst_sub,Prod.snd_sub,p]
    have : i.val = ((v.1 - v.2)%5).toNat := rfl
    omega
  refine ⟨OMA.A0, Equiv.addRight (v - p), OMA.glider_ok, OMA.pres _ hpv, ?_⟩
  rw [Finset.mem_map]
  exact ⟨p, hp, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_504642.main := by
  refine ⟨ℤ × ℤ, inferInstance, OMA.nb, Equiv.addRight ((1,1) : ℤ × ℤ), OMA.A0,
    OMA.nb_card, OMA.nb_symm, ?_, ⟨(0,0), (4,4), ?_⟩, OMA.pres _ (by decide), OMA.glider_ok,
    OMA.cover⟩
  · intro u v
    obtain ⟨a, b⟩ := u
    obtain ⟨c, d⟩ := v
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (OMA.conn0 a b)) (OMA.conn0 c d)
  · unfold obstructingEdge
    decide +kernel
