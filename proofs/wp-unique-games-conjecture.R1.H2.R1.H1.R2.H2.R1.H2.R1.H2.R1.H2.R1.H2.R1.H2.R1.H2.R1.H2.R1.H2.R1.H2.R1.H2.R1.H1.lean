import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/Computability/UniqueGames (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B11 H1: mods 319..342)
-/
section
open scoped Classical BigOperators
variable [_c0 : UgcCut0] [_c1 : UgcCut1] [_c2 : UgcCut2] [_c3 : UgcCut3] [_c4 : UgcCut4] [_c5 : UgcCut5] [_c6 : UgcCut6] [_c7 : UgcCut7] [_c8 : UgcCut8] [_c9 : UgcCut9] [_c10 : UgcCut10]
namespace OAI.UniqueGamesTheorem.Foundations.Complexity.MachinePaddedExpanderFamily
theorem finalTapes_currentSize : ∀ (H : OAI.UniqueGamesTheorem.Foundations.Complexity.MachinePaddedExpanderFamily.SmallTable) (requested : Nat), Eq (OAI.UniqueGamesTheorem.Foundations.Complexity.MachinePaddedExpanderFamily.finalTapes H requested (OAI.UniqueGamesTheorem.Foundations.Complexity.MachinePaddedExpanderFamily.familyTape (Sum.inr OAI.UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamily.ExtraTape.currentSize))) (OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord (OAI.UniqueGamesTheorem.Foundations.PCP.PreprocessingLevels.paddedSize requested)) := _c10.t0
end OAI.UniqueGamesTheorem.Foundations.Complexity.MachinePaddedExpanderFamily
-- [MOD 319] OAI.Computability.UniqueGames.Machines.MachineRegularInternalRow
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularInternalRow
open Turing MachineComposition
open PCP
open Reduction.MachineSubstitution (pushWord stepAux_pushWord)
variable {K Λ σ : Type} [DecidableEq K]
omit [DecidableEq K] in
@[simp] theorem finishFields_zero (tape : Fin 8 → K) : finishFields tape 0 = tape 0 := rfl
omit [DecidableEq K] in
@[simp] theorem finishFields_one (tape : Fin 8 → K) : finishFields tape 1 = tape 4 := rfl
omit [DecidableEq K] in
@[simp] theorem finishFields_two (tape : Fin 8 → K) : finishFields tape 2 = tape 5 := rfl
protected theorem SelectExtraTape.enumList_getElem?_ctorIdx_eq (x : SelectExtraTape) :
    SelectExtraTape.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
protected theorem SelectCopy.enumList_getElem?_ctorIdx_eq (x : SelectCopy) :
    SelectCopy.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
protected theorem SelectAdd.enumList_getElem?_ctorIdx_eq (x : SelectAdd) :
    SelectAdd.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
protected theorem SelectAddStage.enumList_getElem?_ctorIdx_eq (x : SelectAddStage) :
    SelectAddStage.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularInternalRow
end OAI
end
-- [MOD 320] OAI.Computability.UniqueGames.Machines.MachineCloudPrefix
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineCloudPrefix
open Turing MachineComposition
open UniqueGamesTheorem.Foundations.PCP
open scoped BigOperators
variable {σ : Type}
theorem all_padding_sum (t : GraphTables.Table) :
    sumFrom t 0 t.vertices = ∑ v, PreprocessingRegularTables.padding t v := by
  rw [sumFrom_eq_offset t t.vertices (Nat.le_refl _), PreprocessingPaddingOffsets.offset_all]
theorem paddingOrder_eq_prefix (t : GraphTables.Table) (v : Fin t.vertices)
    (j : Fin (PreprocessingRegularTables.padding t v)) :
    (PreprocessingRegularTables.paddingOrder (PreprocessingRegularTables.padding t) ⟨v, j⟩).val =
      sumFrom t 0 v.val + j.val := by
  rw [PreprocessingPaddingOffsets.paddingOrder_val,
    sumFrom_eq_offset t v.val v.isLt.le]
end UniqueGamesTheorem.Foundations.Complexity.MachineCloudPrefix
end OAI
end
-- [MOD 321] OAI.Computability.UniqueGames.Machines.MachineRegularMetadata
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularMetadata
open Turing MachineComposition
open UniqueGamesTheorem.Foundations.PCP
protected theorem Extra.enumList_getElem?_ctorIdx_eq (x : Extra) :
    Extra.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
variable {σ : Type}
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularMetadata
end OAI
end
-- [MOD 322] OAI.Computability.UniqueGames.Machines.MachinePaddedOverlayRuntimeLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachinePaddedOverlayRuntime
open Turing
open PCP
open MachinePaddedOverlay (BaseTable Tape Label State)
end UniqueGamesTheorem.Foundations.Complexity.MachinePaddedOverlayRuntime
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularExecutionBounds
open Turing MachineComposition PCP PCP.PreprocessingRegularTables PCP.PreprocessingCloudIndex
open PCP.PreprocessingMachineBounds MachineRegularInternalRow
theorem coreTimeBound_mono (q L R x v i k o m O L' R' x' v' i' k' o' m' O' : Nat)
    (hL : L ≤ L') (hR : R ≤ R') (hx : x ≤ x') (hv : v ≤ v') (hi : i ≤ i')
    (hk : k ≤ k') (ho : o ≤ o') (hm : m ≤ m') (hO : O ≤ O') :
    coreTimeBound q L R x v i k o m O ≤ coreTimeBound q L' R' x' v' i' k' o' m' O' := by
  unfold coreTimeBound
  gcongr
theorem corePolynomial_eval (q L : Nat) :
    (corePolynomial q).eval L =
      coreTimeBound q L ((rotorPolynomial q).eval L)
        (ExpanderFamily.growth*L) L (ExpanderFamily.growth*L) L
        (ExpanderFamily.growth*L) L (regularPolynomial.eval L) := by
  simp only [corePolynomial, coreTimeBound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega
theorem internal_steps_le (q : Nat) (positive : 0 < q) (t : GraphTables.Table)
    (tables : ∀ v, ExpanderTables.Table (cloudSize t v + padding t v) q)
    (v : Fin t.vertices) (x : PaddedCloud t (padding t) v) (p : Fin q)
    (outputLength : Nat) (houtput : outputLength ≤ regularPolynomial.eval (inputLength t)) :
    coreSteps t (padding t) tables v x p outputLength ≤
      (corePolynomial q).eval (inputLength t) := by
  have hx : (vertexOrder t (padding t) x.val).val ≤ ExpanderFamily.growth * inputLength t :=
    (vertexOrder t (padding t) x.val).isLt.le.trans (regularVertices_le_input t)
  have hi : (paddedCloudRank t (padding t) v x).val ≤ ExpanderFamily.growth * inputLength t :=
    (paddedCloudRank t (padding t) v x).isLt.le.trans (cloudTotal_le_input t v)
  have hv : v.val ≤ inputLength t :=
    v.isLt.le.trans (GraphTables.vertices_le_tableBits_length t)
  have hm : t.darts ≤ inputLength t := GraphTables.darts_le_tableBits_length t
  rw [corePolynomial_eval]
  exact (coreSteps_le q positive t (padding t) tables v x p outputLength).trans
    (coreTimeBound_mono q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ le_rfl
      (cloudRotorBits_le t v (tables v)) hx hv hi (cloudSize_le_input t v)
      (prefix_le_input t v.val) hm houtput)
theorem rowPolynomial_eval (q L : Nat) :
    (rowPolynomial q).eval L =
      ExpanderFamily.growth * L + (ExpanderFamily.growth * L) * (q + 1) + 8192 := by
  simp only [rowPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
theorem actual_row_bound_le (q : Nat) (t : GraphTables.Table) :
    vertexCount t (padding t) + vertexCount t (padding t) * (q + 1) + 8192 ≤
      (rowPolynomial q).eval (inputLength t) := by
  rw [rowPolynomial_eval]
  have h := regularVertices_le_input t
  exact Nat.add_le_add_right (Nat.add_le_add h (Nat.mul_le_mul_right _ h)) _
noncomputable def blockCorePolynomial (q : Nat) : Polynomial Nat :=
  corePolynomial q + Polynomial.C (2*q) * rowPolynomial q
theorem coreTimeBound_add_output (q L R x v i k o m O A : Nat) :
    coreTimeBound q L R x v i k o m (O + A) =
      coreTimeBound q L R x v i k o m O + 2*A := by
  unfold coreTimeBound
  omega
theorem block_core_bound_le (q : Nat) (t : GraphTables.Table)
    (tables : ∀ v, ExpanderTables.Table (cloudSize t v + padding t v) q)
    (v : Fin t.vertices) (x : PaddedCloud t (padding t) v)
    (initialOutput : Nat) (houtput : initialOutput ≤ regularPolynomial.eval (inputLength t)) :
    coreTimeBound q (GraphTables.tableBits t).length
      (encodeWords (ExpanderTableWords.rotationWords (tables v))).length
      (vertexOrder t (padding t) x.val).val v.val (paddedCloudRank t (padding t) v x).val
      (cloudSize t v) (PreprocessingPaddingOffsets.offset (padding t) v.val) t.darts
      (initialOutput + q *
        (vertexCount t (padding t) + vertexCount t (padding t) * (q + 1) + 8192)) ≤
      (blockCorePolynomial q).eval (inputLength t) := by
  have hx : (vertexOrder t (padding t) x.val).val ≤ ExpanderFamily.growth * inputLength t :=
    (vertexOrder t (padding t) x.val).isLt.le.trans (regularVertices_le_input t)
  have hi : (paddedCloudRank t (padding t) v x).val ≤ ExpanderFamily.growth * inputLength t :=
    (paddedCloudRank t (padding t) v x).isLt.le.trans (cloudTotal_le_input t v)
  have hv : v.val ≤ inputLength t :=
    v.isLt.le.trans (GraphTables.vertices_le_tableBits_length t)
  have hm : t.darts ≤ inputLength t := GraphTables.darts_le_tableBits_length t
  have hr := Nat.mul_le_mul_left q (actual_row_bound_le q t)
  have hO := Nat.add_le_add houtput hr
  have h := coreTimeBound_mono q (inputLength t) _ _ _ _ _ _ _ _
    (inputLength t) _ _ _ _ _ _ _ _ le_rfl
    (cloudRotorBits_le t v (tables v)) hx hv hi (cloudSize_le_input t v)
    (prefix_le_input t v.val) hm hO
  simp only [coreTimeBound_add_output] at h ⊢
  rw [← corePolynomial_eval] at h
  simpa only [inputLength, blockCorePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Nat.mul_assoc] using h
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularExecutionBounds
end OAI
end
-- [MOD 323] OAI.Computability.UniqueGames.Machines.MachineRegularFamily
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularFamily
open Turing MachineComposition
open MachineCloudPadding
theorem result_preserves_core (H : SmallTable) (k : Nat) (core : CoreTape → List Bool)
    (i : CoreTape) (hi : i ≠ 7) : frame (resultCore H k core) (.inl i) = core i := by
  simp [frame, resultCore, hi]
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularFamily
end OAI
end
-- [MOD 324] OAI.Computability.UniqueGames.Machines.MachineRegularLift
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularTable
open Turing MachineComposition
namespace Lift
open MachineCloudPadding
variable {K K' Λ Λ' σ τ υ : Type}
variable [DecidableEq K] [DecidableEq K']
end Lift
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularTable
end
end OAI
end
-- [MOD 325] OAI.Computability.UniqueGames.Machines.MachineRegularDummyRow
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularDummyRow
open Turing MachineComposition PCP.GraphTables
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularDummyRow
end OAI
end
-- [MOD 326] OAI.Computability.UniqueGames.Machines.MachineRegularOriginalClean
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularOriginalClean
open Turing MachineComposition PCP PCP.GraphTables PCP.PreprocessingRegularTables
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularOriginalClean
end OAI
end
-- [MOD 327] OAI.Computability.UniqueGames.Machines.MachineRegularVertexBlock
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularVertexBlock
open Turing MachineComposition PCP MachineRegularInternalRow
open PreprocessingCloudIndex PreprocessingRegularTables
variable {σ Λ : Type}
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularVertexBlock
end OAI
end
-- [MOD 328] OAI.Computability.UniqueGames.Machines.MachineRegularOriginalBody
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularOriginalBody
open Turing MachineComposition PCP
open PreprocessingCloudIndex PreprocessingRegularTables
open MachineRegularTable
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularOriginalBody
end OAI
end
-- [MOD 329] OAI.Computability.UniqueGames.Machines.MachineRegularOriginalBodyBounds
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularOriginalBodyBounds
open Turing MachineComposition PCP PreprocessingCloudIndex PreprocessingRegularTables
open PreprocessingMachineBounds MachineRegularOriginalBody
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularOriginalBodyBounds
end
end OAI
end
-- [MOD 330] OAI.Computability.UniqueGames.Machines.MachineRegularOwnerCleanup
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularOwnerCleanup
open Turing MachineComposition
variable {Λ : Type}
@[simp] theorem finalTapes_prefix (base : Tape → List Bool) (d o : Nat) :
    finalTapes base d o prefixTape = encodeWord (d + o) := by
  simp [finalTapes_apply, cleanupTapes, prefixTape, localRank, count, rotor,
    padding, level, dummyFuel, core]
theorem finalTapes_empty (base : Tape → List Bool) (d o : Nat) (k : Tape)
    (hk : k ∈ cleanupTapes) : finalTapes base d o k = [] := by
  rw [finalTapes_apply, if_pos hk]
@[simp] theorem finalTapes_scratch (base : Tape → List Bool) (d o : Nat) :
    finalTapes base d o scratch = base scratch := by
  apply finalTapes_other
  · simp [cleanupTapes, scratch, localRank, count, rotor, padding, level, dummyFuel, core]
  · decide
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularOwnerCleanup
end OAI
end
-- [MOD 331] OAI.Computability.UniqueGames.Machines.MachineRegularOwnerProgram
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularOwnerBody
open Turing MachineComposition PCP
open PreprocessingCloudIndex PreprocessingRegularTables
open MachineRegularTable
open PreprocessingRegularLoopWords
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularOwnerBody
end OAI
end
-- [MOD 332] OAI.Computability.UniqueGames.Machines.MachineRegularOwnerBody
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularOwnerBody
open Turing MachineComposition PCP
open PreprocessingCloudIndex PreprocessingRegularTables
open MachineRegularTable PreprocessingRegularLoopWords
theorem working_update_output (data : Data) (fuel saved word : List Bool) :
    Function.update (working data fuel saved) (core 8) word =
      working { data with output := word } fuel saved := by
  funext j
  cases j with
  | inl j => cases j with
    | inl i => fin_cases i <;>
        simp [working, core, MachineRegularOriginalBody.frame, MachineRegularMetadata.frame]
    | inr j => cases j with
      | inl e => cases e <;>
          simp [working, core, MachineRegularOriginalBody.frame, MachineRegularMetadata.frame]
      | inr e => simp [working, core, MachineRegularOriginalBody.frame]
  | inr i => simp [working, core]
@[simp] theorem working_scratch (data : Data) (fuel saved : List Bool) :
    working data fuel saved scratch = saved := rfl
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularOwnerBody
end OAI
end
-- [MOD 333] OAI.Computability.UniqueGames.Machines.MachineRegularOwnerBodyBounds
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularOwnerBodyBounds
open Turing MachineComposition PCP PreprocessingCloudIndex PreprocessingRegularTables
open PreprocessingMachineBounds PreprocessingRegularLoopWords
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularOwnerBodyBounds
end
end OAI
end
-- [MOD 334] OAI.Computability.UniqueGames.Machines.MachineRegularTable
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularTable
open Turing MachineComposition
open UniqueGamesTheorem.Foundations.PCP
namespace Header
protected theorem Extra.enumList_getElem?_ctorIdx_eq (x : Extra) :
    Extra.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
@[simp] theorem update_frame_table (t n v f s m i w a N R e o x : List Bool) :
    Function.update (frame t n v f s m i w a N R e o) tableTape x =
      frame x n v f s m i w a N R e o := by
  funext k
  cases k with
  | inl k =>
      cases k with
      | inner j => cases j <;> rfl
      | bound => rfl
      | remaining => rfl
      | total => rfl
  | inr j => cases j <;> rfl
@[simp] theorem update_frame_scratch (t n v f s m i w a N R e o x : List Bool) :
    Function.update (frame t n v f s m i w a N R e o) scratchTape x =
      frame t n v f s m i w x N R e o := by
  funext k
  cases k with
  | inl k =>
      cases k with
      | inner j => cases j <;> rfl
      | bound => rfl
      | remaining => rfl
      | total => rfl
  | inr j => cases j <;> rfl
protected theorem Field.enumList_getElem?_ctorIdx_eq (x : Field) :
    Field.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
protected theorem CopyPhase.enumList_getElem?_ctorIdx_eq (x : CopyPhase) :
    CopyPhase.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
variable {σ : Type}
end Header
namespace Fuel
variable {K Λ σ : Type} [DecidableEq K]
theorem guard_succ (fuel : K) (body : Λ) (exit : Option Λ)
    (base : K → List Bool) (n : Nat) (ambient : σ) (register : Option Bool) :
    TM2.stepAux (guard fuel body exit) (ambient, register)
      (Function.update base fuel (encodeWord (n + 1))) =
      ⟨some body, (ambient, none), Function.update base fuel (encodeWord n)⟩ := by
  simp [guard, TM2.stepAux, encodeWord, List.replicate_succ]
theorem guard_zero (fuel : K) (body : Λ) (exit : Option Λ)
    (base : K → List Bool) (ambient : σ) (register : Option Bool) :
    TM2.stepAux (guard fuel body exit) (ambient, register)
      (Function.update base fuel (encodeWord 0)) =
      ⟨exit, (ambient, none), Function.update base fuel []⟩ := by
  cases exit <;> simp [guard, TM2.stepAux, encodeWord]
theorem increment_step (counter : K) (next : Λ) (base : K → List Bool)
    (n : Nat) (state : σ) :
    TM2.stepAux (increment counter next) state (Function.update base counter (encodeWord n)) =
      ⟨some next, state, Function.update base counter (encodeWord (n + 1))⟩ := by
  simp [increment, TM2.stepAux, encodeWord, List.replicate_succ]
end Fuel
namespace Top
instance tapeBEq : BEq Tape where
  beq a b := decide (a = b)
instance tapeLawfulBEq : LawfulBEq Tape where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _
protected theorem CopyPhase.enumList_getElem?_ctorIdx_eq (x : CopyPhase) :
    CopyPhase.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
theorem old_output_eq_originalPrefix (H : BaseTable) (t : GraphTables.Table) (k : Nat) :
    Header.headerBits PreprocessingRegularTables.internalDegree t ++ oldPrefix H t k =
      PreprocessingRegularBounds.originalPrefix t (PreprocessingRegularTables.padding t)
        (PreprocessingRegularTables.familyCloudTable H t) k := rfl
end Top
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularTable
end OAI
end
-- [MOD 335] OAI.Computability.UniqueGames.Machines.MachineRegularTableTrace
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularTable.Top
open Turing MachineComposition
open UniqueGamesTheorem.Foundations.PCP
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularTable.Top
end OAI
end
-- [MOD 336] OAI.Computability.UniqueGames.Machines.MachineRegularTableBoundsLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularTable.Top
open Turing MachineComposition PCP PreprocessingRegularTables
open PreprocessingRegularBounds PreprocessingMachineBounds
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularTable.Top
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularTableRuntime
open Turing
open PCP
open MachineRegularTable.Top (Tape Label State coreTape readyState)
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularTableRuntime
end OAI
end
-- [MOD 337] OAI.Computability.UniqueGames.Machines.MachineUnaryEqualityBit
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineUnaryEqualityBit
open Turing
open MachineComposition
variable {K Λ A : Type} [DecidableEq K]
protected theorem Label.enumList_getElem?_ctorIdx_eq (x : Label) :
    Label.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
end UniqueGamesTheorem.Foundations.Complexity.MachineUnaryEqualityBit
end OAI
end
-- [MOD 338] OAI.Computability.UniqueGames.PCP.PortTableLookup
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.PortTableLookup
variable {n d : Nat}
theorem vertices_word (table : PortTables.Table n d) :
    (PortTables.tableWords table)[0]? = some n := rfl
theorem darts_word (table : PortTables.Table n d) :
    (PortTables.tableWords table)[1]? = some (n * d) := rfl
theorem accepts_word (table : PortTables.Table n d) (e : Fin n × Fin d)
    (a b : PortTables.Label) :
    (PortTables.tableWords table)[4 + 4098 * (PortTables.rowIndex n d e).val +
        (GraphTables.relationIndex (a, b)).val]? =
      some (GraphTables.bitWord (PortTables.accepts table e a b)) :=
  relation_word table (PortTables.rowIndex n d e) (GraphTables.relationIndex (a, b))
theorem rotor_lookups (table : PortTables.Table n d) (e : Fin n × Fin d) :
    (PortTables.tableWords table)[3 + 4098 * (PortTables.rowIndex n d e).val]? =
      some (table.reverseIndex[PortTables.rowIndex n d e].val) ∧
    (PortTables.tableWords table)[2 + 4098 * (table.reverseIndex[PortTables.rowIndex n d e]).val]? =
      some ((PortTables.rotation table e).1.val) :=
  ⟨reverse_word table (PortTables.rowIndex n d e), rotation_head_word table e⟩
end UniqueGamesTheorem.Foundations.PCP.PortTableLookup
end
end OAI
end
-- [MOD 339] OAI.Computability.UniqueGames.Machines.PoweringMachineRelationLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRelation
open Turing
open MachineComposition
open PCP
variable {K Λ σ : Type} [DecidableEq K]
variable {n d : Nat}
theorem value_eq_accepts (table : PortTables.Table n d) (vertex : Fin n) (port : Fin d)
    (left right : PortTables.Label) :
    value table vertex port (GraphTables.relationIndex (left, right)) =
      GraphTables.bitWord (PortTables.accepts table (vertex, port) left right) := rfl
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRelation
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRotor
open Turing
open MachineComposition
open PCP
variable {K Λ σ : Type} [DecidableEq K]
variable {n d : Nat}
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRotor
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineWord
open Turing
open MachineComposition
open PCP
variable {K Λ σ : Type} [DecidableEq K]
variable {n d : Nat}
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineWord
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineTapes
theorem wordSharedRole_ne_rowOutput (target : Bool) :
    ∀ i : Fin 6, wordSharedRole target i ≠ 10 := by
  cases target <;> decide
theorem wordPlacement_ne_rowOutput {t max : Nat} (ht : t ≤ max) (target : Bool)
    (i : PoweringMachineWord.Tape t) : wordPlacement ht target i ≠ rowOutput max := by
  cases i with
  | inl i =>
      intro h
      exact wordSharedRole_ne_rowOutput target i (Sum.inl.inj h)
  | inr j =>
      refine Fin.cases ?_ (fun i => ?_) j
      · intro h
        change (Sum.inl (1 : Fin 11) : Tape max) = .inl (10 : Fin 11) at h
        have hne : (1 : Fin 11) ≠ 10 := by decide
        exact hne (Sum.inl.inj h)
      · intro h
        change (Sum.inr (Fin.castLE ht i) : Tape max) = .inl (10 : Fin 11) at h
        cases h
theorem shared_ne_wordPlacement_succ {t max : Nat} (ht : t ≤ max) (target : Bool)
    (role : Fin 11) (i : Fin t) :
    (Sum.inl role : Tape max) ≠ wordPlacement ht target (.inr i.succ) := by
  intro h
  change (Sum.inl role : Tape max) = .inr (Fin.castLE ht i) at h
  cases h
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineTapes
end OAI
end
-- [MOD 340] OAI.Computability.UniqueGames.Machines.PoweringMachineEqualityField
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineEqualityField
open Turing
open MachineComposition
open PCP
variable {K Λ A : Type} [DecidableEq K]
variable {max l r n d : Nat}
theorem finalTapes_output (graph : PortTables.Table n d) (hl : l ≤ max) (hr : r ≤ max)
    (placement : Tape max → K) (distinct : Function.Injective placement) (vertex : Fin n)
    (left : Fin l → Fin d) (right : Fin r → Fin d) (base : K → List Bool) :
    finalTapes graph hl hr placement vertex left right base (placement (.inl 10)) =
      MachineUnaryEqualityBit.bitEncoding (resultBit graph vertex left right) ++
        base (placement (.inl 10)) := by
  unfold finalTapes
  rw [Function.update_self,
    wordTapes_role graph hr placement distinct true vertex right _ 10
      (by decide) (by decide) (by decide) (by decide),
    wordTapes_role graph hl placement distinct false vertex left base 10
      (by decide) (by decide) (by decide) (by decide)]
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineEqualityField
end
end OAI
end
-- [MOD 341] OAI.Computability.UniqueGames.Machines.PoweringMachineLoop
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMachineLoop
open Turing
protected theorem HeaderTape.enumList_getElem?_ctorIdx_eq (x : HeaderTape) :
    HeaderTape.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
protected theorem HeaderLabel.enumList_getElem?_ctorIdx_eq (x : HeaderLabel) :
    HeaderLabel.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
theorem pushTrue_pushBound {K Λ σ : Type} (destination : K) (count : Nat)
    (next : TM2.Stmt (fun _ : K => Bool) Λ σ) :
    Runtime.statementPushBound (pushTrue destination count next) =
      count + Runtime.statementPushBound next := by
  induction count generalizing next with
  | zero => simp [pushTrue]
  | succ count ih => simp only [pushTrue, ih, Runtime.statementPushBound]; omega
variable {K Λ σ : Type} [DecidableEq K]
theorem vertexLoop_output (counter output : K) (different : output ≠ counter)
    (base : K → List Bool) (suffix : List Bool) (rowBlock : Nat → List Bool) (n : Nat) :
    MachineUnaryCounter.counterTapes counter (rowBase output base rowBlock n 0) 0 suffix output =
      remainingRows rowBlock n 0 ++ base output := by
  simp [MachineUnaryCounter.counterTapes, rowBase, different]
theorem vertexLoop_varying_output (counter output : K) (different : output ≠ counter)
    (base : Nat → K → List Bool) (suffix : List Bool)
    (rowBlock : Nat → List Bool) (n : Nat) :
    MachineUnaryCounter.counterTapes counter
        (varyingRowBase output base rowBlock n 0) 0 suffix output =
      remainingRows rowBlock n 0 ++ base n output := by
  simp [MachineUnaryCounter.counterTapes, varyingRowBase, different]
end UniqueGamesTheorem.Foundations.Complexity.PoweringMachineLoop
end OAI
end
-- [MOD 342] OAI.Computability.UniqueGames.Machines.PoweringMasterState
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.PoweringMasterState
open Turing
open MachineFixedBlockMap
def compareEquiv (N : Nat) : Master N ≃ CompareState N :=
  (MachineUnaryEqualityBit.compareStateEquiv (Buffer N)).symm
@[simp] theorem compareEquiv_apply (N : Nat) (buffer : Buffer N)
    (flag : Bool) (left right : Option Bool) :
    compareEquiv N ((buffer, (flag, left)), right) = (buffer, (flag, (left, right))) := rfl
@[simp] theorem compareEquiv_symm_apply (N : Nat) (buffer : Buffer N)
    (flag : Bool) (left right : Option Bool) :
    (compareEquiv N).symm (buffer, (flag, (left, right))) = ((buffer, (flag, left)), right) := rfl
@[simp] theorem rowEquiv_apply (N : Nat) (buffer : Buffer N)
    (flag : Bool) (left right : Option Bool) :
    rowEquiv N ((buffer, (flag, left)), right) = ((flag, (left, right)), buffer) := rfl
@[simp] theorem rowEquiv_symm_apply (N : Nat) (buffer : Buffer N)
    (flag : Bool) (left right : Option Bool) :
    (rowEquiv N).symm ((flag, (left, right)), buffer) = ((buffer, (flag, left)), right) := rfl
@[simp] theorem compareEquiv_withBuffer {N : Nat} (buffer : Buffer N) :
    compareEquiv N (withBuffer buffer) = (buffer, (false, (none, none))) := rfl
@[simp] theorem clearBuffer_apply {N : Nat} (buffer : Buffer N)
    (flag : Bool) (left right : Option Bool) :
    clearBuffer ((buffer, (flag, left)), right) =
      ((emptyBuffer N, (flag, left)), right) := rfl
section Row
variable {K Λ : Type} [DecidableEq K] {N M : Nat}
end Row
end UniqueGamesTheorem.Foundations.Complexity.PoweringMasterState
end
end OAI
end
end

theorem OMA.solution : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _c0 _c1 _c2 _c3 _c4 _c5 _c6 _c7 _c8 _c9 _c10
  exact {
    t0 := OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineEqualityField.finalTapes_output
  }
