import OMAStatements.S_mo_165691
import Mathlib

namespace OMA.H165691
open OMA.S_mo_165691
noncomputable section

variable {ι M : Type} [AddCommGroup M]

def dHom (act : ι → M →+ M) : List ι → (M →+ (List ι →₀ M))
  | [] => 0
  | i :: w => (Finsupp.singleAddHom w).comp (act i) - (prepend i).comp (dHom act w)

lemma dHom_eq (act : ι → M →+ M) : ∀ w m, dHom act w m = differential act w m
  | [], m => by simp [dHom, differential]
  | i :: w, m => by simp [dHom, differential, dHom_eq act w m]

def DD (act : ι → M →+ M) : (List ι →₀ M) →+ (List ι →₀ M) := Finsupp.liftAddHom (dHom act)

lemma DD_single (act : ι → M →+ M) (w : List ι) (m : M) :
    DD act (Finsupp.single w m) = differential act w m := by
  rw [DD, Finsupp.liftAddHom_apply_single, dHom_eq]

def prependList : List ι → (List ι →₀ M) →+ (List ι →₀ M)
  | [] => AddMonoidHom.id _
  | a :: p => (prepend a).comp (prependList p)

lemma prependList_append (j : ι) : ∀ (p : List ι) (z : List ι →₀ M),
    prependList (p ++ [j]) z = prependList p (prepend j z)
  | [], z => by simp [prependList]
  | a :: p, z => by simp [prependList, prependList_append j p z]

lemma face0 {k : Type} [Field k] [Module k M] (act : ι → M →+ M) (j : ι) (s : List ι) (m : M) :
    ∀ p : List ι, lodayFace (fun _ _ => (0 : ι →₀ k)) act j s p m
      = prependList p (Finsupp.single s (act j m))
  | [] => by simp [lodayFace, prependList]
  | a :: p => by simp [lodayFace, prependList, face0 act j s m p]

lemma loday0 {k : Type} [Field k] [Module k M] (act : ι → M →+ M) :
    ∀ (w p : List ι) (m : M), lodayBoundary (fun _ _ => (0 : ι →₀ k)) act p w m
      = prependList p (differential act w m)
  | [], p, m => by rw [lodayBoundary]; simp [differential]
  | j :: s, p, m => by
    rw [lodayBoundary, face0, loday0 act s (p ++ [j]) m, prependList_append, differential,
      map_sub]

lemma diff_act (act : ι → M →+ M) (hc : ∀ i j m, act i (act j m) = act j (act i m)) (i : ι) :
    ∀ (w : List ι) (m : M), differential act w (act i m)
      = Finsupp.mapRange.addMonoidHom (act i) (differential act w m)
  | [], m => by simp [differential]
  | j :: w, m => by
    rw [differential, differential, diff_act act hc i w m, map_sub, hc]
    simp [prepend,Finsupp.embDomain_mapRange]

lemma homotopy (act : ι → M →+ M) (i : ι) :
    (DD act).comp (prepend i) + (prepend i).comp (DD act) = Finsupp.mapRange.addMonoidHom (act i) := by
  apply Finsupp.addHom_ext
  intro w m
  simp [prepend,Finsupp.embDomain_single, DD_single, differential]

end
end OMA.H165691

open OMA.H165691 OMA.S_mo_165691 in
set_option maxHeartbeats 650000 in
theorem OMA.solution : type_of% @OMA.S_mo_165691.main := by
  intro k ι M _ _ _ action comm act
  have hc : ∀ i j m, act i (act j m) = act j (act i m) := fun i j m => comm i j m
  refine ⟨DD act, fun w m => DD_single act w m, fun w m => ?_, fun z => ?_, fun i z => ?_⟩
  · rw [DD_single, loday0]; rfl
  · have : (DD act).comp (DD act) = 0 := by
      apply Finsupp.addHom_ext
      intro w m
      change DD act (DD act (Finsupp.single w m)) = 0
      rw [DD_single]
      induction w with
      | nil => simp [differential]
      | cons i w ih =>
        have h := DFunLike.congr_fun (homotopy act i) (differential act w m)
        simp only [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,ih,map_zero,add_zero] at h
        rw [differential,map_sub,h,DD_single,diff_act act hc]
        simp
    exact DFunLike.congr_fun this z
  · exact DFunLike.congr_fun (homotopy act i) z
