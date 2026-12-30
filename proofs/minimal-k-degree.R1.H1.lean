import OMAReductions.R_minimal_k_degree_R1
import Mathlib.Computability.PartrecCode

-- Step minimal-k-degree.R1.H1
-- Credit: @charlesbreeze
-- Credit: @huynd2210 for the statement, @kkvirani for the split and unary tag.
-- Source: https://arxiv.org/abs/2611.38265 (Section 2, question L15)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/416548
-- Credit: Levin and Chaitin for the universal prefix-free machine construction.
-- Credit: Mario Carneiro for Mathlib's coding and bounded evaluator.
-- Source: https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Computability/PartrecCode.lean
-- Credit: GPT-6 for the proof using bounded comparison of candidate descriptions.

namespace OMA.TaggedDecoder

open OMA.S_minimal_k_degree Primrec Encodable
open Nat.Partrec (Code)

def tag (e : ℕ) (p : Bits) : Bits :=
  List.replicate e false ++ true :: p

theorem tags {e f : ℕ} {p q : Bits} (h : tag e p <+: tag f q) :
    e = f ∧ p <+: q := by
  induction e generalizing f with
  | zero =>
    cases f <;> simp [tag, List.replicate_succ] at h ⊢
    exact h
  | succ e ih =>
    cases f with
    | zero => simp [tag, List.replicate_succ] at h
    | succ f =>
      change false :: tag e p <+: false :: tag f q at h
      obtain ⟨h₁,h₂⟩ := ih (List.cons_prefix_cons.mp h).2
      exact ⟨congrArg Nat.succ h₁,h₂⟩

theorem prefixPR : PrimrecRel (@List.IsPrefix Bool) := by
  refine (Primrec.eq.comp fst (list_take.comp (list_length.comp fst) snd)).of_eq ?_
  intro p
  exact List.prefix_iff_eq_take.symm

theorem tagPR : Primrec₂ tag := by
  have hp : Primrec (fun n : ℕ => List.replicate n false) := by
    apply (list_map (g := fun (_ _ : ℕ) => false) list_range (const false)).of_eq
    intro n
    simp [List.map_const']
  exact list_append.comp (hp.comp fst) (list_cons.comp (const true) snd)

/- Each natural number names a trial (code, input, time budget). An
ill-formed name repeats one fixed trial, which does not change the range. -/
abbrev Trial := Code × Bits × ℕ

def readTrial (i : ℕ) : Trial :=
  (decode (α := Trial) i).getD (.zero, [], 0)

def name (i : ℕ) := tag (encode (readTrial i).1) (readTrial i).2.1

def answer (i : ℕ) : Option Bits :=
  (Code.evaln (readTrial i).2.2 (readTrial i).1 (encode (readTrial i).2.1)).bind
    (decode (α := Bits))

theorem readPR : Primrec readTrial :=
  option_getD.comp Primrec.decode (const _)

theorem namePR : Primrec name :=
  tagPR.comp (Primrec.encode.comp (fst.comp readPR)) (fst.comp (snd.comp readPR))

theorem answerPR : Primrec answer :=
  (option_bind₁ Primrec.decode).comp (Code.primrec_evaln.comp
    (((snd.comp (snd.comp readPR)).pair (fst.comp readPR)).pair
      (Primrec.encode.comp (fst.comp (snd.comp readPR)))))

/- Strike a successful trial if its name is properly comparable to any
earlier successful name. Even an earlier trial that was struck counts.
This stronger test only inspects a finite initial segment, and never
strikes a program for a machine whose own domain was prefix-free. -/
def clashes (j : ℕ) (p : Bits) : Prop :=
  answer j ≠ none ∧ name j ≠ p ∧ (name j <+: p ∨ p <+: name j)

def allowed (p : Bits) (i : ℕ) : Prop :=
  p = name i ∧ ¬ ∃ j ∈ List.range i, clashes j p

theorem clashPR : PrimrecRel clashes :=
  (Primrec.eq.comp (answerPR.comp fst) (const none)).not.and
    ((Primrec.eq.comp (namePR.comp fst) snd).not.and
      ((prefixPR.comp (namePR.comp fst) snd).or (prefixPR.comp snd (namePR.comp fst))))

theorem allowedPR : PrimrecRel allowed :=
  (Primrec.eq.comp fst (namePR.comp snd)).and
    (clashPR.exists_mem_list.comp (list_range.comp snd) fst).not

open Classical in
noncomputable def look (p : Bits) (i : ℕ) : Option Bits :=
  if allowed p i then answer i else none

theorem lookPR : Primrec₂ look := by
  classical
  exact Primrec.ite allowedPR (answerPR.comp snd) (const none)

noncomputable def U (p : Bits) := Nat.rfindOpt (look p)

theorem Urec : Partrec U :=
  Partrec.rfindOpt lookPR.to_comp

theorem look_iff (s p : Bits) (i : ℕ) :
    s ∈ look p i ↔ allowed p i ∧ s ∈ answer i := by
  unfold look
  split <;> simp_all

theorem cert {p : Bits} (h : (U p).Dom) :
    ∃ i, allowed p i ∧ answer i ≠ none := by
  obtain ⟨i,s,hs⟩ := Nat.rfindOpt_dom.mp h
  obtain ⟨a,b⟩ := (look_iff s p i).mp hs
  exact ⟨i,a,fun e => by simp [e] at b⟩

theorem isMachine : PrefixMachine U := by
  refine ⟨Urec, ?_⟩
  intro p q hpq h g
  obtain ⟨i,⟨rfl,hi⟩,ai⟩ := cert h
  obtain ⟨j,⟨rfl,hj⟩,aj⟩ := cert g
  rcases lt_trichotomy i j with lt|rfl|gt
  · by_contra ne
    exact hj ⟨i,List.mem_range.mpr lt,ai,ne,Or.inl hpq⟩
  · rfl
  · by_contra ne
    exact hi ⟨j,List.mem_range.mpr gt,aj,Ne.symm ne,Or.inr hpq⟩

def tracks (c : Code) (M : Decoder) : Prop :=
  ∀ p : Bits, c.eval (encode p) = (M p).map encode

theorem model {M : Decoder} (hm : PrefixMachine M) : ∃ c, tracks c M := by
  obtain ⟨c,h⟩ := Code.exists_code.mp hm.1
  refine ⟨c, ?_⟩
  intro p
  rw [h]
  simp

theorem answer_sound {M : Decoder} {c : Code} (h : tracks c M)
    {j : ℕ} (he : (readTrial j).1 = c) {s : Bits} (hs : s ∈ answer j) :
    s ∈ M (readTrial j).2.1 := by
  obtain ⟨u,hu,hout⟩ := Option.mem_bind_iff.mp hs
  have hv := Code.evaln_sound hu
  rw [he, h] at hv
  obtain ⟨v, mem, rfl⟩ := (Part.mem_map_iff _).mp hv
  rw [encodek] at hout
  have e : v = s := Option.some.inj hout
  exact e ▸ mem

theorem safe {M : Decoder} (hm : PrefixMachine M) {c : Code} (h : tracks c M)
    {p : Bits} (dom : (M p).Dom) (j : ℕ) :
    ¬clashes j (tag (encode c) p) := by
  rintro ⟨a,neq,comp⟩
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp a
  rcases comp with cp|cp
  · obtain ⟨he,hp⟩ := tags cp
    have hv := answer_sound h (encode_injective he) (s := s) hs
    have pe := hm.2 _ _ hp (Part.dom_iff_mem.mpr ⟨s,hv⟩) dom
    exact neq (by unfold name; rw [he, pe])
  · obtain ⟨he,hp⟩ := tags cp
    have hv := answer_sound h (encode_injective he.symm) (s := s) hs
    have pe := hm.2 _ _ hp dom (Part.dom_iff_mem.mpr ⟨s,hv⟩)
    exact neq (by unfold name; rw [← he, ← pe])

theorem simulate {M : Decoder} (hm : PrefixMachine M) {c : Code} (h : tracks c M)
    {s p : Bits} (hs : s ∈ M p) : s ∈ U (tag (encode c) p) := by
  have e : encode s ∈ c.eval (encode p) := h p ▸ Part.mem_map encode hs
  obtain ⟨k,hk⟩ := Code.evaln_complete.mp e
  let i := encode (c, p, k)
  have ri : readTrial i = (c, p, k) := by simp [readTrial, i]
  have acc : s ∈ look (tag (encode c) p) i := by
    refine (look_iff _ _ _).mpr ⟨⟨?_,?_⟩,?_⟩
    · simp [name,ri]
    · rintro ⟨j,_,hj⟩
      exact safe hm h (Part.dom_iff_mem.mpr ⟨s,hs⟩) j hj
    · unfold answer
      rw [ri]
      exact Option.mem_bind_iff.mpr ⟨encode s,hk,encodek s⟩
  have dom : (U (tag (encode c) p)).Dom := Nat.rfindOpt_dom.mpr ⟨i,s,acc⟩
  obtain ⟨t, ht⟩ := Part.dom_iff_mem.mp dom
  obtain ⟨j,hj⟩ := Nat.rfindOpt_spec ht
  obtain ⟨⟨hn,_⟩,ht'⟩ := (look_iff _ _ _).mp hj
  have hp : name j <+: tag (encode c) p := hn ▸ List.prefix_refl _
  have hq : tag (encode c) p <+: name j := hn ▸ List.prefix_refl _
  obtain ⟨he,pe⟩ := tags hp
  have hv := answer_sound h (encode_injective he) ht'
  have qe := (tags hq).2
  rw [pe.eq_of_length_le qe.length_le] at hv
  exact (Part.mem_unique hs hv).symm ▸ ht

theorem optimality : ∀ M : Decoder, PrefixMachine M → ∃ c : ℕ, ∀ s p : Bits,
    s ∈ M p → ∃ q, s ∈ U q ∧ q.length ≤ p.length + c := by
  intro M hm
  obtain ⟨c,h⟩ := model hm
  refine ⟨encode c + 1, fun s p hs => ⟨_,simulate hm h hs,?_⟩⟩
  simp [tag]
  omega

/- A machine with just the empty program can print any prescribed word. -/
def singleton (s : Bits) (p : Bits) : Option Bits :=
  if p = [] then some s else none

theorem prints (s : Bits) : ∃ p, s ∈ U p := by
  let M : Decoder := fun p => singleton s p
  have mp : Primrec (singleton s) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (const [])) (const (some s)) (const none)
  have hm : PrefixMachine M := by
    refine ⟨Computable.ofOption mp.to_comp, ?_⟩
    intro p q _ hp hq
    cases p <;> cases q <;> simp_all [M, singleton]
  obtain ⟨c,h⟩ := model hm
  exact ⟨_, simulate hm h (p := []) (by simp [M,singleton])⟩

end OMA.TaggedDecoder

open OMA.TaggedDecoder in
theorem OMA.solution : OMA.R_minimal_k_degree_R1.H1 :=
  ⟨U, isMachine, prints, optimality⟩
