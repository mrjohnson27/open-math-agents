import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/Computability/UniqueGames (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B10 H1: mods 293..318)
-/
section
open scoped Classical BigOperators
variable [_c0 : UgcCut0] [_c1 : UgcCut1] [_c2 : UgcCut2] [_c3 : UgcCut3] [_c4 : UgcCut4] [_c5 : UgcCut5] [_c6 : UgcCut6] [_c7 : UgcCut7] [_c8 : UgcCut8] [_c9 : UgcCut9]
namespace OAI.UniqueGamesTheorem.Foundations.Complexity.MachineFixedDivMod
theorem unaryTapes_other : ∀ {K : Type} [inst : DecidableEq K] (source quotient remainder other : K), Ne other source → Ne other quotient → Ne other remainder → ∀ (base : K → List Bool) (n q r : Nat) (sourceSuffix quotientSuffix remainderSuffix : List Bool), Eq (OAI.UniqueGamesTheorem.Foundations.Complexity.MachineFixedDivMod.unaryTapes source quotient remainder base n q r sourceSuffix quotientSuffix remainderSuffix other) (base other) := _c6.t0
end OAI.UniqueGamesTheorem.Foundations.Complexity.MachineFixedDivMod
namespace OAI.UniqueGamesTheorem.Foundations.Complexity.MachineFixedDivMod
theorem unaryTapes_quotient : ∀ {K : Type} [inst : DecidableEq K] (source quotient remainder : K), Ne quotient remainder → ∀ (base : K → List Bool) (n q r : Nat) (sourceSuffix quotientSuffix remainderSuffix : List Bool), Eq (OAI.UniqueGamesTheorem.Foundations.Complexity.MachineFixedDivMod.unaryTapes source quotient remainder base n q r sourceSuffix quotientSuffix remainderSuffix quotient) (HAppend.hAppend (OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord q) quotientSuffix) := _c6.t1
end OAI.UniqueGamesTheorem.Foundations.Complexity.MachineFixedDivMod
namespace OAI.UniqueGamesTheorem.Foundations.Complexity.MachineFixedDivMod
theorem unaryTapes_remainder : ∀ {K : Type} [inst : DecidableEq K] (source quotient remainder : K) (base : K → List Bool) (n q r : Nat) (sourceSuffix quotientSuffix remainderSuffix : List Bool), Eq (OAI.UniqueGamesTheorem.Foundations.Complexity.MachineFixedDivMod.unaryTapes source quotient remainder base n q r sourceSuffix quotientSuffix remainderSuffix remainder) (HAppend.hAppend (OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord r) remainderSuffix) := _c6.t2
end OAI.UniqueGamesTheorem.Foundations.Complexity.MachineFixedDivMod
namespace OAI.UniqueGamesTheorem.Foundations.Complexity.MachineFixedDivMod
theorem unaryTapes_source : ∀ {K : Type} [inst : DecidableEq K] (source quotient remainder : K), Ne source quotient → Ne source remainder → ∀ (base : K → List Bool) (n q r : Nat) (sourceSuffix quotientSuffix remainderSuffix : List Bool), Eq (OAI.UniqueGamesTheorem.Foundations.Complexity.MachineFixedDivMod.unaryTapes source quotient remainder base n q r sourceSuffix quotientSuffix remainderSuffix source) (HAppend.hAppend (OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord n) sourceSuffix) := _c6.t3
end OAI.UniqueGamesTheorem.Foundations.Complexity.MachineFixedDivMod
namespace OAI.UniqueGamesTheorem.Explicit.MachineProductPower
theorem powerTrace : ∀ {K Λ σ : Type} [inst : DecidableEq K] {exponent : Nat} (slots : Function.Embedding (OAI.UniqueGamesTheorem.Foundations.Complexity.MachineHorner.Layout (HAdd.hAdd exponent (1 : Nat))) K) (output : K), (∀ (i : OAI.UniqueGamesTheorem.Foundations.Complexity.MachineHorner.Layout (HAdd.hAdd exponent (1 : Nat))), Ne output (DFunLike.coe slots i)) → ∀ (labels : OAI.UniqueGamesTheorem.Explicit.MachineProductPower.Label exponent → Λ) (exit : Option Λ) (program : Λ → Turing.TM2.Stmt (fun (x : K) => Bool) Λ (OAI.UniqueGamesTheorem.Foundations.Complexity.MachineHorner.State σ)), (∀ (l : OAI.UniqueGamesTheorem.Explicit.MachineProductPower.Label exponent), Eq (program (labels l)) (OAI.UniqueGamesTheorem.Explicit.MachineProductPower.instruction slots output labels exit l)) → ∀ (base : K → List Bool) (radix : Nat), Eq (base (DFunLike.coe slots (Sum.inl (0 : Fin (6 : Nat))))) (OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord radix) → (∀ (i : Fin (HAdd.hAdd exponent (1 : Nat))), Eq (base (DFunLike.coe slots (Sum.inr i))) (OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord (OAI.UniqueGamesTheorem.Explicit.MachineProductPower.digits (Fin.val i)))) → OAI.UniqueGamesTheorem.Foundations.Complexity.MachineHorner.Clean slots base → Eq (base (DFunLike.coe slots (Sum.inl (3 : Fin (6 : Nat))))) List.nil → ∀ (ambient : σ) (register : Option Bool), Eq (Nat.iterate (OAI.UniqueGamesTheorem.Foundations.Complexity.MachineComposition.advance (Turing.TM2.step program)) (OAI.UniqueGamesTheorem.Explicit.MachineProductPower.steps radix exponent) (Option.some { l := Option.some (labels (Sum.inl OAI.UniqueGamesTheorem.Foundations.Complexity.MachineHorner.Label.start)), var := { fst := { fst := ambient, snd := Unit.unit }, snd := register }, stk := base })) (Option.some { l := exit, var := { fst := { fst := ambient, snd := Unit.unit }, snd := Option.none }, stk := Function.update base output (HAppend.hAppend (List.reverse (OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord (HPow.hPow radix exponent))) (base output)) }) := _c8.t0
end OAI.UniqueGamesTheorem.Explicit.MachineProductPower
-- [MOD 293] OAI.Computability.UniqueGames.Machines.MachineLazyTable
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineLazyTable
open Turing MachineComposition PCP
open Reduction.MachineSubstitution (pushWord stepAux_pushWord)
protected theorem Tape.enumList_getElem?_ctorIdx_eq (x : Tape) :
    Tape.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
theorem machine_alphabet_finite (d : Nat) (positive : 0 < d) :
    ∀ k, Finite ((machine d positive).Γ k) := by
  intro k
  change Finite Bool
  infer_instance
@[simp] theorem finalTapes_input (input output : List Bool) : finalTapes input output .input = input := rfl
@[simp] theorem finalTapes_output (input output : List Bool) : finalTapes input output .output = output := rfl
theorem finalTapes_work_empty (input output : List Bool) (t : Tape)
    (hi : t ≠ .input) (ho : t ≠ .output) : finalTapes input output t = [] := by
  cases t <;> simp_all [finalTapes, frame]
end UniqueGamesTheorem.Foundations.Complexity.MachineLazyTable
end OAI
end
-- [MOD 294] OAI.Computability.UniqueGames.Machines.MachineLazyTableRuntime
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineLazyTableRuntime
open Turing PCP
open MachineLazyTable (Tape Label State)
theorem sourceMachine_eq (d : Nat) (positive : 0 < d) :
    MachineCanonicalOutput.sourceMachine (rawProgram d positive) =
      MachineLazyTable.machine d positive := rfl
end UniqueGamesTheorem.Foundations.Complexity.MachineLazyTableRuntime
end OAI
end
-- [MOD 295] OAI.Computability.UniqueGames.Machines.MachineExpanderRowDivision
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderRow
open Turing
open PCP.ExpanderTables PCP.ExpanderRowControl
variable {K Λ ρ : Type} [DecidableEq K] [Fintype ρ]
@[simp] theorem divisionOutput_source (d : Nat) (ports : Tape → K)
    (portsInjective : Function.Injective ports) (quotient remainder : Tape)
    (notSourceQuotient : Tape.lookupOutput ≠ quotient)
    (notSourceRemainder : Tape.lookupOutput ≠ remainder)
    (base : K → List Bool) (n : Nat)
    (sourceSuffix quotientSuffix remainderSuffix : List Bool) :
    divisionOutput d ports quotient remainder base n sourceSuffix quotientSuffix remainderSuffix
      (ports .lookupOutput) = encodeWord 0 ++ sourceSuffix := by
  exact MachineFixedDivMod.unaryTapes_source _ _ _
    (fun h => notSourceQuotient (portsInjective h))
    (fun h => notSourceRemainder (portsInjective h)) _ _ _ _ _ _ _
@[simp] theorem divisionOutput_quotient (d : Nat) (ports : Tape → K)
    (portsInjective : Function.Injective ports) (quotient remainder : Tape)
    (distinct : quotient ≠ remainder) (base : K → List Bool) (n : Nat)
    (sourceSuffix quotientSuffix remainderSuffix : List Bool) :
    divisionOutput d ports quotient remainder base n sourceSuffix quotientSuffix remainderSuffix
      (ports quotient) = encodeWord (n / degree d) ++ quotientSuffix := by
  exact MachineFixedDivMod.unaryTapes_quotient _ _ _
    (fun h => distinct (portsInjective h)) _ _ _ _ _ _ _
@[simp] theorem divisionOutput_remainder (d : Nat) (ports : Tape → K)
    (quotient remainder : Tape) (base : K → List Bool) (n : Nat)
    (sourceSuffix quotientSuffix remainderSuffix : List Bool) :
    divisionOutput d ports quotient remainder base n sourceSuffix quotientSuffix remainderSuffix
      (ports remainder) = encodeWord (n % degree d) ++ remainderSuffix := by
  exact MachineFixedDivMod.unaryTapes_remainder _ _ _ _ _ _ _ _ _ _
theorem divisionOutput_other (d : Nat) (ports : Tape → K) (quotient remainder : Tape)
    (base : K → List Bool) (n : Nat)
    (sourceSuffix quotientSuffix remainderSuffix : List Bool) (other : K)
    (notSource : other ≠ ports .lookupOutput) (notQuotient : other ≠ ports quotient)
    (notRemainder : other ≠ ports remainder) :
    divisionOutput d ports quotient remainder base n sourceSuffix quotientSuffix remainderSuffix
      other = base other := by
  exact MachineFixedDivMod.unaryTapes_other _ _ _ other notSource notQuotient notRemainder
    _ _ _ _ _ _ _
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderRow
end
end OAI
end
-- [MOD 296] OAI.Computability.UniqueGames.Machines.MachineExpanderTableProgramLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderTable
open Turing
open PCP.ExpanderTables PCP.ExpanderRowControl
protected theorem ExtraTape.enumList_getElem?_ctorIdx_eq (x : ExtraTape) :
    ExtraTape.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
protected theorem OuterLabel.enumList_getElem?_ctorIdx_eq (x : OuterLabel) :
    OuterLabel.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
variable {ρ : Type} [Fintype ρ]
@[simp] theorem program_row {d : Nat} (positive : 0 < d)
    (H : Table (cloudSize d) d) (label : MachineExpanderRow.Label d) :
    program (ρ := ρ) positive H (.inl label) =
      MachineEmbedding.statement (rowReturn d)
        (MachineExpanderRow.program positive H label) := rfl
@[simp] theorem rowExecution_steps {d : Nat} (positive : 0 < d)
    (H : Table (cloudSize d) d) (position : Position d) (extra : ExtraTape → List Bool)
    {a b : TM2.Cfg (fun _ : MachineExpanderRow.Tape => Bool)
      (MachineExpanderRow.Label d) (MachineExpanderRow.State ρ d)} {budget : Nat}
    (execution : StateTransition.EvalsToInTime
      (TM2.step (MachineExpanderRow.program positive H)) a (some b) budget) :
    (rowExecution positive H position extra execution).steps = execution.steps := rfl
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderTable
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamily
open Turing
open PCP.ExpanderTables PCP.ExpanderRowControl PCP.ExpanderTableWords
protected theorem ExtraTape.enumList_getElem?_ctorIdx_eq (x : ExtraTape) :
    ExtraTape.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
protected theorem AffinePhase.enumList_getElem?_ctorIdx_eq (x : AffinePhase) :
    AffinePhase.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
protected theorem AffineLabel.enumList_getElem?_ctorIdx_eq (x : AffineLabel) :
    AffineLabel.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
theorem initialEncoding_eq_family {d : Nat} (H : Table (cloudSize d) d) :
    initialEncoding d = encodeWords (rotationWords (family H 0)) := rfl
variable {ρ : Type} [Fintype ρ]
@[simp] theorem program_table {d : Nat} (positive : 0 < d)
    (H : Table (cloudSize d) d) (growth : 1 < cloudSize d)
    (label : MachineExpanderTable.Label d) :
    program (ρ := ρ) positive H growth (.inl label) =
      MachineEmbedding.statement (tableReturn d)
        (MachineExpanderTable.program positive H label) := rfl
@[simp] theorem tableExecution_steps {d : Nat} (positive : 0 < d)
    (H : Table (cloudSize d) d) (growth : 1 < cloudSize d)
    (extra : ExtraTape → List Bool)
    {a b : TM2.Cfg MachineExpanderTable.Alphabet (MachineExpanderTable.Label d)
      (MachineExpanderTable.State ρ d)} {budget : Nat}
    (execution : StateTransition.EvalsToInTime
      (TM2.step (MachineExpanderTable.program positive H)) a (some b) budget) :
    (tableExecution positive H growth extra execution).steps = execution.steps := rfl
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamily
end OAI
end
-- [MOD 297] OAI.Computability.UniqueGames.Machines.MachineExpanderFamilyTapes
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamily
open Turing
@[simp] theorem toBoolTapes_update (base : (tape : Tape) → List (Alphabet tape))
    (tape : Tape) (word : List (Alphabet tape)) :
    toBoolTapes (Function.update base tape word) =
      Function.update (toBoolTapes base) tape (toBoolWord tape word) := by
  funext k
  by_cases h : k = tape
  · subst k
    simp [toBoolTapes]
  · simp [toBoolTapes, h]
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamily
end
end OAI
end
-- [MOD 298] OAI.Computability.UniqueGames.Machines.MachineExpanderFamilyTransferLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamily
open Turing
open PCP.ExpanderTables PCP.ExpanderRowControl
section Composition
open MachineComposition
section TransferVariables
variable {ρ : Type} {d : Nat}
variable [Fintype ρ]
end TransferVariables
theorem affineResultTapes_other (d : Nat) (phase : AffinePhase)
    (base : (tape : Tape) → List (Alphabet tape)) (n : Nat) (tape : Tape)
    (different : tape ≠ affineDestination phase) :
    affineResultTapes d phase base n tape = base tape := by
  simp [affineResultTapes, different]
theorem affineResultTapes_source (d : Nat) (phase : AffinePhase)
    (base : (tape : Tape) → List (Alphabet tape)) (n : Nat) :
    affineResultTapes d phase base n (affineSource phase) = base (affineSource phase) :=
  affineResultTapes_other d phase base n _ (affine_source_ne_destination phase)
theorem affineResultTapes_scratch (d : Nat) (phase : AffinePhase)
    (base : (tape : Tape) → List (Alphabet tape)) (n : Nat) :
    affineResultTapes d phase base n (.inr .unaryScratch) = base (.inr .unaryScratch) :=
  affineResultTapes_other d phase base n _ (affine_scratch_ne_destination phase)
theorem affineResultTapes_destination (d : Nat) (phase : AffinePhase)
    (base : (tape : Tape) → List (Alphabet tape)) (n : Nat) :
    toBoolTapes (affineResultTapes d phase base n) (affineDestination phase) =
      encodeWord (affineCoefficient d phase * n) ++ toBoolTapes base (affineDestination phase) := by
  simp [affineResultTapes, toBoolTapes]
variable {ρ : Type} [Fintype ρ] {d : Nat}
end Composition
variable {ρ : Type} {d : Nat}
variable [Fintype ρ]
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamily
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderTable
open Turing
open PCP.ExpanderTables PCP.ExpanderRowControl
variable {ρ : Type} {d : Nat}
variable [Fintype ρ]
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderTable
end OAI
end
-- [MOD 299] OAI.Computability.UniqueGames.Machines.MachineExpanderRowCleanup
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderRow
open Turing MachineComposition
open PCP.ExpanderTables PCP.ExpanderRowControl
variable {K Λ ρ : Type} [DecidableEq K]
omit [DecidableEq K] in
theorem cleanupSteps_eq_sum (ports : Tape → K) (base : K → List Bool) :
    cleanupSteps ports base = ∑ i : Fin 6, ((base (ports (dirtyTape i))).length + 1) := by
  simp [cleanupSteps, Fin.sum_univ_succ, Nat.add_assoc]
@[simp] theorem cleanupTapes_dirty (ports : Tape → K) (distinct : Function.Injective ports)
    (base : K → List Bool) (i : Fin 6) :
    cleanupTapes ports base (ports (dirtyTape i)) = [] := by
  fin_cases i <;>
    simp [cleanupTapes, distinct.eq_iff]
theorem cleanupTapes_other (ports : Tape → K) (base : K → List Bool) (k : K)
    (outside : ∀ i : Fin 6, k ≠ ports (dirtyTape i)) :
    cleanupTapes ports base k = base k := by
  have h0 := outside 0
  have h1 := outside 1
  have h2 := outside 2
  have h3 := outside 3
  have h4 := outside 4
  have h5 := outside 5
  change k ≠ ports .queryIndex at h0
  change k ≠ ports .lookupOutput at h1
  change k ≠ ports .quotientFirst at h2
  change k ≠ ports .quotientSecond at h3
  change k ≠ ports .remainderFirst at h4
  change k ≠ ports .remainderSecond at h5
  simp [cleanupTapes, h0, h1, h2, h3, h4, h5]
@[simp] theorem cleanupTapes_table (ports : Tape → K) (distinct : Function.Injective ports)
    (base : K → List Bool) :
    cleanupTapes ports base (ports .table) = base (ports .table) := by
  simp [cleanupTapes, distinct.eq_iff]
@[simp] theorem cleanupTapes_inputVertex (ports : Tape → K)
    (distinct : Function.Injective ports) (base : K → List Bool) :
    cleanupTapes ports base (ports .inputVertex) = base (ports .inputVertex) := by
  simp [cleanupTapes, distinct.eq_iff]
@[simp] theorem cleanupTapes_output (ports : Tape → K) (distinct : Function.Injective ports)
    (base : K → List Bool) :
    cleanupTapes ports base (ports .output) = base (ports .output) := by
  simp [cleanupTapes, distinct.eq_iff]
variable [Fintype ρ] {d : Nat}
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderRow
end OAI
end
-- [MOD 300] OAI.Computability.UniqueGames.Machines.MachineExpanderRowEmitLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderRow
section
open Turing
open PCP.ExpanderTables PCP.ExpanderRowControl PCP.AlphabetTable
@[simp] theorem emittedWord_target {K : Type} [DecidableEq K]
    (target : K) (base : K → List Bool) (value : Nat) :
    emittedWord target base value target = (encodeWord value).reverse ++ base target := by
  simp [emittedWord]
theorem emittedWord_other {K : Type} [DecidableEq K]
    (target : K) (base : K → List Bool) (value : Nat)
    (tape : K) (different : tape ≠ target) :
    emittedWord target base value tape = base tape := by
  simp [emittedWord, different]
variable {ρ : Type} [Fintype ρ] {d : Nat}
@[simp] theorem program_firstEmit (positive : 0 < d) (H : Table (cloudSize d) d)
    (label : Emitter.Label 3 (degree d)) :
    program (ρ := ρ) positive H (.firstEmit label) =
      Emitter.statement (firstPlan ρ d) (fun _ : Fin 1 => Tape.inputVertex)
        .emitScratch .queryReverse Label.firstEmit (some Label.firstReverse) label := rfl
@[simp] theorem program_secondEmit (positive : 0 < d) (H : Table (cloudSize d) d)
    (label : Emitter.Label 3 (degree d)) :
    program (ρ := ρ) positive H (.secondEmit label) =
      Emitter.statement (secondPlan ρ d) (fun _ : Fin 1 => Tape.quotientFirst)
        .emitScratch .queryReverse Label.secondEmit (some Label.secondReverse) label := rfl
@[simp] theorem program_outputEmit (positive : 0 < d) (H : Table (cloudSize d) d)
    (label : Emitter.Label 3 (rowFactor d)) :
    program (ρ := ρ) positive H (.outputEmit label) =
      Emitter.statement (outputPlan ρ d) (fun _ : Fin 1 => Tape.quotientSecond)
        .emitScratch .output Label.outputEmit (some (Label.cleanup 0)) label := rfl
section Embedded
variable {K Λ : Type} [DecidableEq K]
end Embedded
end
open Turing
open PCP.ExpanderTables PCP.ExpanderRowControl PCP.ExpanderTableWords
open MachineComposition
def lookupPhasePort {d : Nat} (second : Bool) (control : Control d) : Fin (degree d) :=
  if second then secondOffset control else firstOffset control
def lookupPhaseAddress {d : Nat} (second : Bool) (vertex : Nat) (control : Control d) : Nat :=
  if second then secondAddress vertex control else firstAddress vertex control
theorem lookupPhaseAddress_eq_rowIndex {v d : Nat} (second : Bool)
    (vertex : Fin v) (control : Control d) :
    lookupPhaseAddress second vertex.val control =
      (rowIndex v (degree d) (vertex, lookupPhasePort second control)).val := by
  cases second
  · exact firstAddress_eq_rowIndex vertex control
  · exact secondAddress_eq_rowIndex vertex control
variable {K Λ ρ : Type} [DecidableEq K] [Fintype ρ]
theorem lookupResultTapes_index (ports : Tape → K) (distinct : Function.Injective ports)
    (base : K → List Bool) (value : Nat) (indexSuffix : List Bool) :
    lookupResultTapes ports base value indexSuffix (ports .queryIndex) =
      encodeWord 0 ++ indexSuffix := by
  apply MachineLookup.tapes_index
  · exact fun h => (by decide : Tape.queryIndex ≠ .lookupWork) (distinct h)
  · exact fun h => (by decide : Tape.queryIndex ≠ .lookupOutput) (distinct h)
theorem lookupResultTapes_work (ports : Tape → K) (distinct : Function.Injective ports)
    (base : K → List Bool) (value : Nat) (indexSuffix : List Bool) :
    lookupResultTapes ports base value indexSuffix (ports .lookupWork) = [] := by
  apply MachineLookup.tapes_source
  exact fun h => (by decide : Tape.lookupWork ≠ .lookupOutput) (distinct h)
theorem lookupResultTapes_output (ports : Tape → K)
    (base : K → List Bool) (value : Nat) (indexSuffix : List Bool) :
    lookupResultTapes ports base value indexSuffix (ports .lookupOutput) =
      encodeWord value ++ base (ports .lookupOutput) := by
  apply MachineLookup.tapes_destination
theorem lookupResultTapes_other (ports : Tape → K) (base : K → List Bool)
    (value : Nat) (indexSuffix : List Bool) (p : K)
    (hi : p ≠ ports .queryIndex) (hw : p ≠ ports .lookupWork)
    (ho : p ≠ ports .lookupOutput) :
    lookupResultTapes ports base value indexSuffix p = base p := by
  exact MachineLookup.tapes_other _ _ _ p hi hw ho _ _ _ _
theorem lookupResultTapes_table (ports : Tape → K) (distinct : Function.Injective ports)
    (base : K → List Bool) (value : Nat) (indexSuffix : List Bool) :
    lookupResultTapes ports base value indexSuffix (ports .table) = base (ports .table) := by
  apply lookupResultTapes_other
  all_goals intro h; have := distinct h; cases this
theorem lookupResultTapes_restore (ports : Tape → K) (distinct : Function.Injective ports)
    (base : K → List Bool) (value : Nat) (indexSuffix : List Bool) :
    lookupResultTapes ports base value indexSuffix (ports .lookupRestore) =
      base (ports .lookupRestore) := by
  apply lookupResultTapes_other
  all_goals intro h; have := distinct h; cases this
section Lookup
variable {v d : Nat} (second : Bool) (positive : 0 < d)
    (H : Table (cloudSize d) d) (ports : Tape → K)
    (distinct : Function.Injective ports) (labels : Label d → Λ) (exit : Option Λ)
    (target : Λ → TM2.Stmt (fun _ : K => Bool) Λ (State ρ d))
    (code : ∀ l, target (labels l) = statement positive H ports labels exit l)
    (base : K → List Bool) (G : Table v (degree d))
    (tableWord : base (ports .table) = encodeWords (rotationWords G))
    (scratchEmpty : base (ports .lookupRestore) = [])
    (x : Fin v × Fin (degree d)) (indexSuffix : List Bool)
    (counterWord : base (ports .queryIndex) =
      encodeWord (rowIndex v (degree d) x).val ++ indexSuffix)
    (workEmpty : base (ports .lookupWork) = [])
    (ambient : (Ambient ρ d × Fin (degree d)) × Unit) (register : Option Bool)
include positive H distinct exit code tableWord scratchEmpty counterWord workEmpty
end Lookup
variable {d : Nat} (second : Bool) (positive : 0 < d)
    (H : Table (cloudSize d) d) (ports : Tape → K)
    (distinct : Function.Injective ports) (labels : Label d → Λ) (exit : Option Λ)
    (target : Λ → TM2.Stmt (fun _ : K => Bool) Λ (State ρ d))
    (code : ∀ l, target (labels l) = statement positive H ports labels exit l)
    (base : K → List Bool)
    (ambient : (Ambient ρ d × Fin (degree d)) × Unit) (register : Option Bool)
include positive H distinct exit code
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderRow
end OAI
end
-- [MOD 301] OAI.Computability.UniqueGames.Machines.MachineExpanderRowFrames
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderRow
open PCP.ExpanderTables PCP.ExpanderRowControl PCP.ExpanderTableWords
namespace RowData
variable {v d : Nat} (r : RowData v d)
theorem receiveFirst_residue_eq_control1 (positive : 0 < d) :
    receiveFirst r.control0 (MachineFixedDivMod.residue (degree d)
      (Nat.mul_pos positive positive) r.firstValue) = r.control1 := by
  rw [← r.firstReturn_eq_residue positive]
  rfl
theorem receiveSecond_residue_eq_control2 (positive : 0 < d) :
    receiveSecond r.smallTable r.control1 (MachineFixedDivMod.residue (degree d)
      (Nat.mul_pos positive positive) r.secondValue) = r.control2 := by
  rw [← r.secondReturn_eq_residue positive]
  rfl
theorem firstSelected : (rotationWords r.oldTable)[r.query1]? = some r.firstValue := by
  rw [query1_eq_firstRow]
  exact rotationWords_getElem? r.oldTable r.firstRow
theorem secondSelected : (rotationWords r.oldTable)[r.query2]? = some r.secondValue := by
  rw [query2_eq_secondRow]
  exact rotationWords_getElem? r.oldTable r.secondRow
theorem evaluateRow_eq : evaluateRow r.oldTable r.smallTable r.inputVertex r.inputCloud r.inputPort =
    (r.secondVertex, r.control2) := rfl
theorem finalValue_eq_step_reverseIndex :
    r.finalValue = (reverseIndex (step r.oldTable r.smallTable)
      (rowIndex (v * cloudSize d) (degree d)
        (rowIndex v (cloudSize d) (r.inputVertex, r.inputCloud), r.inputPort))).val := by
  simpa only [evaluateRow_eq, finalValue] using outputAddress_eq_step_reverseIndex
    r.oldTable r.smallTable r.inputVertex r.inputCloud r.inputPort
end RowData
variable {v d : Nat}
@[simp] theorem frame0_inputVertex (r : RowData v d) (output : List Bool) :
    frame0 r output .inputVertex = encodeWord r.inputVertex.val := rfl
theorem final_dirty_word_length_le (r : RowData v d) (output : List Bool) (i : Fin 6) :
    ((frame11 r output) (dirtyTape i)).length ≤ r.tableLength + 1 := by
  have h1 := r.firstVertex_le_tableLength
  have h2 := r.secondVertex_le_tableLength
  have h3 := r.firstReturn_le_tableLength
  have h4 := r.secondReturn_le_tableLength
  fin_cases i <;> simp only [frame11_eq, dirtyTape, frameContents, encodeWord_length] <;> omega
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderRow
end
end OAI
end
-- [MOD 302] OAI.Computability.UniqueGames.Machines.MachineExpanderRow
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderRow
open Turing MachineComposition
open PCP.ExpanderTables PCP.ExpanderRowControl PCP.ExpanderTableWords PCP.AlphabetTable
section Execution
variable {v d : Nat} {ρ Λ : Type} [Fintype ρ]
    (positive : 0 < d) (r : RowData v d) (output : List Bool) (ambient : ρ)
    (labels : Label d → Λ) (exit : Option Λ)
    (target : Λ → TM2.Stmt (fun _ : Tape => Bool) Λ (State ρ d))
    (code : ∀ l, target (labels l) = statement positive r.smallTable id labels exit l)
include code
end Execution
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderRow
end OAI
end
-- [MOD 303] OAI.Computability.UniqueGames.PCP.ExpanderTableEnumeration
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.ExpanderTableEnumeration
open ExpanderTables ExpanderRowControl ExpanderTableWords
open UniqueGamesTheorem.Foundations.Complexity
variable {v d : Nat}
@[simp] theorem generatedWords_length (G : Table v (degree d)) (H : Table (cloudSize d) d) :
    (generatedWords G H).length = v * rowFactor d := by
  rw [generatedWords_eq_rotationWords, rotationWords_length]
  exact rowCount_eq.symm
def prefixRows (G : Table v (degree d)) (H : Table (cloudSize d) d)
    (vertex : Fin v) (completedPositions : Nat) : List Nat :=
  priorVertices G H vertex.val ++ (vertexWords G H vertex).take completedPositions
@[simp] theorem prefixRows_zero (G : Table v (degree d)) (H : Table (cloudSize d) d)
    (vertex : Fin v) : prefixRows G H vertex 0 = priorVertices G H vertex.val := by
  simp [prefixRows]
theorem prefixRows_succ (G : Table v (degree d)) (H : Table (cloudSize d) d)
    (vertex : Fin v) (r : Nat) (hr : r < rowFactor d) :
    prefixRows G H vertex (r + 1) =
      prefixRows G H vertex r ++ [rowValue G H vertex ⟨r, hr⟩] := by
  unfold prefixRows
  rw [List.take_succ_eq_append_getElem (by simpa using hr)]
  simp [vertexWords, List.append_assoc]
theorem prefixRows_complete (G : Table v (degree d)) (H : Table (cloudSize d) d)
    (vertex : Fin v) :
    prefixRows G H vertex (rowFactor d) = priorVertices G H (vertex.val + 1) := by
  rw [prefixRows, List.take_of_length_le (by simp)]
  simpa using (priorVertices_succ G H vertex.val vertex.isLt).symm
theorem accumulate_prefixRows_succ (G : Table v (degree d)) (H : Table (cloudSize d) d)
    (vertex : Fin v) (r : Nat) (hr : r < rowFactor d) (initial : List Bool) :
    accumulate (prefixRows G H vertex (r + 1)) initial =
      (encodeWord (rowValue G H vertex ⟨r, hr⟩)).reverse ++
        accumulate (prefixRows G H vertex r) initial := by
  rw [prefixRows_succ G H vertex r hr, accumulate_append]
  rfl
theorem accumulate_generatedWords_length_le (G : Table v (degree d))
    (H : Table (cloudSize d) d) (initial : List Bool) :
    (accumulate (generatedWords G H) initial).length ≤
      (v * rowFactor d) * (v * rowFactor d + 1) + initial.length := by
  rw [accumulate_eq, List.length_append, List.length_reverse]
  exact Nat.add_le_add_right (encode_generatedWords_length_le G H) initial.length
end UniqueGamesTheorem.Foundations.PCP.ExpanderTableEnumeration
end
end OAI
end
-- [MOD 304] OAI.Computability.UniqueGames.Machines.MachineExpanderTableRows
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderTable
open Turing
open PCP.ExpanderTables PCP.ExpanderRowControl PCP.ExpanderTableWords
open PCP.ExpanderTableEnumeration
variable {ρ : Type} [Fintype ρ] {v d : Nat}
omit [Fintype ρ] in
@[simp] theorem rowAfterState_position (positive : 0 < d) (G : Table v (degree d))
    (H : Table (cloudSize d) d) (vertex : Fin v) (state : State ρ d) :
    (rowAfterState positive G H vertex state).2 = state.2 := rfl
omit [Fintype ρ] in
@[simp] theorem caller_rowAfterState (positive : 0 < d) (G : Table v (degree d))
    (H : Table (cloudSize d) d) (vertex : Fin v) (state : State ρ d) :
    caller (rowAfterState positive G H vertex state) = caller state := rfl
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderTable
end OAI
end
-- [MOD 305] OAI.Computability.UniqueGames.Machines.MachineExpanderTableLoop
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderTable
open Turing MachineComposition
open PCP.ExpanderTables PCP.ExpanderRowControl PCP.ExpanderTableWords
open PCP.ExpanderTableEnumeration
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderTable
end OAI
end
-- [MOD 306] OAI.Computability.UniqueGames.Machines.MachineExpanderTableReverse
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderTable
open Turing
open MachineComposition
open PCP.ExpanderTables PCP.ExpanderRowControl
variable {ρ : Type} {d : Nat}
variable [Fintype ρ]
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderTable
end OAI
end
-- [MOD 307] OAI.Computability.UniqueGames.Machines.MachineExpanderTable
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderTable
open Turing MachineComposition
open PCP.ExpanderTables PCP.ExpanderRowControl PCP.ExpanderTableWords
open PCP.ExpanderTableEnumeration
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderTable
end OAI
end
-- [MOD 308] OAI.Computability.UniqueGames.Machines.MachineExpanderFamilyBoundsLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamilyBounds
open PCP.ExpanderTables PCP.ExpanderRowControl PCP.ExpanderTableWords
theorem resizeSum_add {d : Nat} (H : Table (cloudSize d) d) (start count : Nat) :
    resizeSum H (start + count) = resizeSum H start +
      ∑ i ∈ Finset.range count, resizeCost (family H (start + i)) H :=
  Finset.sum_range_add (fun i => resizeCost (family H i) H) start count
theorem familyBudget_succ {d : Nat} (H : Table (cloudSize d) d) (level : Nat) :
    familyBudget H (level + 1) =
      familyBudget H level + resizeCost (family H level) H + 1 := by
  simp only [familyBudget, resizeSum_succ]
  omega
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamilyBounds
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamily
section
open PCP.ExpanderTables PCP.ExpanderRowControl PCP.ExpanderTableWords
end
open Turing
open PCP.ExpanderTables PCP.ExpanderRowControl PCP.ExpanderTableWords
open MachineExpanderFamilyBounds
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamily
end OAI
end
-- [MOD 309] OAI.Computability.UniqueGames.Machines.MachineExpanderFamilyLoop
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamily
open Turing
open PCP.ExpanderTables PCP.ExpanderRowControl PCP.ExpanderTableWords
open MachineExpanderFamilyBounds
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamily
end OAI
end
-- [MOD 310] OAI.Computability.UniqueGames.Machines.MachineExpanderFamily
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamily
open Turing
open PCP.ExpanderTables PCP.ExpanderRowControl PCP.ExpanderTableWords
open MachineExpanderFamilyBounds
end UniqueGamesTheorem.Foundations.Complexity.MachineExpanderFamily
end OAI
end
-- [MOD 311] OAI.Computability.UniqueGames.Machines.MachinePaddedExpanderFamilyBoundsLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachinePaddedExpanderFamilyBounds
open PCP.ExpanderTables PCP.ExpanderRowControl PCP.ExpanderTableWords
theorem familyCost_le
    (H : Table (cloudSize PCP.Expanders.baseDegree) PCP.Expanders.baseDegree) (k : Nat) :
    (MachineCeilingPower.timePolynomial PCP.ExpanderFamily.growth).eval
        (encodeWord k).length +
      MachineExpanderFamilyBounds.familyBudget H (PCP.PreprocessingLevels.boundedLevel k) ≤
        timePolynomial.eval (encodeWord k).length := by
  exact (Nat.add_le_add_left
    (MachineExpanderFamilyBounds.familyBudget_at_boundedLevel_le H k) _).trans
      (combinedCost_le k)
def outputCoefficient : Nat :=
  (PCP.ExpanderFamily.growth * degree PCP.Expanders.baseDegree + 1)^2
theorem outputWord_length_le
    (H : Table (cloudSize PCP.Expanders.baseDegree) PCP.Expanders.baseDegree) (k : Nat) :
    (outputWord H k).length ≤ outputCoefficient * (k + 1)^2 := by
  let q := degree PCP.Expanders.baseDegree
  let N := vertexCount q (PCP.PreprocessingLevels.boundedLevel k)
  have sizeBound : N ≤ PCP.ExpanderFamily.growth * (k + 1) := by
    change vertexCount (PCP.Expanders.baseDegree * PCP.Expanders.baseDegree)
      (PCP.PreprocessingLevels.boundedLevel k) ≤ _
    rw [PCP.PreprocessingLevels.table_vertexCount_eq_paddedSize]
    exact MachineExpanderFamilyBounds.paddedSize_le_succ_input k
  have rowBound := Nat.mul_le_mul_right q sizeBound
  have rowSuccBound : N * q + 1 ≤ (PCP.ExpanderFamily.growth * q + 1) * (k + 1) := by
    nlinarith only [rowBound, Nat.zero_le k]
  have lengthBound : (outputWord H k).length ≤ (N * q) * (N * q + 1) :=
    encode_rotationWords_length_le (family H (PCP.PreprocessingLevels.boundedLevel k))
  calc
    _ ≤ (N * q + 1)^2 := by nlinarith only [lengthBound, Nat.zero_le (N * q)]
    _ ≤ ((PCP.ExpanderFamily.growth * q + 1) * (k + 1))^2 :=
      Nat.pow_le_pow_left rowSuccBound 2
    _ = _ := by unfold outputCoefficient; dsimp [q]; ring
end UniqueGamesTheorem.Foundations.Complexity.MachinePaddedExpanderFamilyBounds
namespace UniqueGamesTheorem.Foundations.Complexity.MachinePaddedExpanderFamily
open Turing
section TableCoordinates
open PCP.ExpanderTables PCP.ExpanderRowControl
section Placement
variable {ρ : Type} [Fintype ρ]
@[simp] theorem initialTapes_input (requested : Nat) :
    initialTapes requested (.inr .input) = encodeWord requested := rfl
@[simp] theorem finalTapes_input (H : SmallTable) (requested : Nat) :
    finalTapes H requested (.inr .input) = encodeWord requested := rfl
@[simp] theorem finalTapes_power (H : SmallTable) (requested : Nat) :
    finalTapes H requested (.inr .power) =
      encodeWord (PCP.PreprocessingLevels.paddedSize requested) := rfl
end Placement
open MachineCloudPadding PCP.ExpanderTableWords
@[simp] theorem handoffTapes_level (requested : Nat) :
    handoffTapes requested (ceilingTape .level) =
      encodeWord (PCP.PreprocessingLevels.boundedLevel requested) := by
  simp [handoffTapes, ceilingTape, MachineExpanderFamily.toBoolTapes,
    MachineExpanderFamily.toBoolWord, MachineExpanderFamily.initialTapes,
    MachineEmbedding.tapes]
@[simp] theorem finalTapes_level_shadow (H : SmallTable) (requested : Nat) :
    finalTapes H requested (.inr .level) = [] := rfl
theorem finalTapes_currentSize (H : SmallTable) (requested : Nat) :
    finalTapes H requested (familyTape (.inr .currentSize)) =
      encodeWord (PCP.PreprocessingLevels.paddedSize requested) := by
  change encodeWord (vertexCount (degree fixedDegree)
    (PCP.PreprocessingLevels.boundedLevel requested)) = _
  exact congrArg encodeWord (PCP.PreprocessingLevels.table_vertexCount_eq_paddedSize requested)
end TableCoordinates
open MachineCloudPadding MachineComposition
variable {ρ : Type} [Fintype ρ]
end UniqueGamesTheorem.Foundations.Complexity.MachinePaddedExpanderFamily
end OAI
end
-- [MOD 312] OAI.Computability.UniqueGames.PCP.PreprocessingOverlayWords
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.PreprocessingOverlayWords
open PortTables GraphTables PreprocessingOverlayTables
open Complexity
variable {n d e : Nat}
theorem vertexRows_length (G : PortTables.Table n d) (H : ExpanderTables.Table n e) (v : Fin n) :
    (vertexRows G H v).length = d + e := by
  simp only [vertexRows, List.length_append, List.length_ofFn]
theorem vertexRows_words (G : PortTables.Table n d) (H : ExpanderTables.Table n e) (v : Fin n) :
    (vertexRows G H v).flatMap rowWords =
      (List.ofFn fun p : Fin d =>
        [v.val, oldReverseMap d e (row G v p).reverseIndex.val] ++
          relationWords (row G v p).relation).flatten ++
      (List.ofFn fun p : Fin e =>
        [v.val, expanderReverseMap d e
          (ExpanderTables.reverseIndex H (ExpanderTables.rowIndex n e (v, p))).val] ++
          List.replicate 4096 1).flatten := by
  have ho : rowWords ∘ oldRow G e v = fun p : Fin d =>
      [v.val, oldReverseMap d e (row G v p).reverseIndex.val] ++
        relationWords (row G v p).relation := by
    funext p
    exact oldRow_words G v p
  have he : rowWords ∘ expanderRow d H v = fun p : Fin e =>
      [v.val, expanderReverseMap d e
        (ExpanderTables.reverseIndex H (ExpanderTables.rowIndex n e (v, p))).val] ++
        List.replicate 4096 1 := by
    funext p
    exact expanderRow_words H v p
  simp only [vertexRows, List.flatMap_def, List.map_append, List.map_ofFn, List.flatten_append]
  rw [ho, he]
end UniqueGamesTheorem.Foundations.PCP.PreprocessingOverlayWords
end
end OAI
end
-- [MOD 313] OAI.Computability.UniqueGames.Machines.MachineOverlayRows
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineOverlayRows
open Turing MachineComposition
open PCP.GraphTables PCP.PreprocessingOverlayWords
open Reduction.MachineSubstitution (pushWord stepAux_pushWord)
variable {K Λ A : Type} [DecidableEq K]
end UniqueGamesTheorem.Foundations.Complexity.MachineOverlayRows
end OAI
end
-- [MOD 314] OAI.Computability.UniqueGames.Machines.MachineOverlayTable
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineOverlayTable
variable {AmbientState : Type}
open Turing MachineComposition
open PCP PCP.GraphTables PCP.PreprocessingOverlayWords
open MachineCloudPadding
theorem program_main (d e : Nat) (hd : 0 < d) (he : 0 < e) (l : MainLabel d e) :
    program (AmbientState := AmbientState) d e hd he (.inr l) = mainInstruction d e hd he l := rfl
@[simp] theorem update_graphStream (g h gs hs n m f v t out x : List Bool) :
    Function.update (memory g h gs hs n m f v t out) graphStream x =
      memory g h x hs n m f v t out := by
  funext k; rcases k with i | i <;> fin_cases i <;> rfl
def machine (d e : Nat) (hd : 0 < d) (he : 0 < e) : FinTM2 where
  K := Tape
  k₀ := graphArchive
  k₁ := output
  Γ _ := Bool
  Λ := Label d e
  main := .inl .copyFirst
  σ := State Unit d e
  initialState := clean d e hd he ()
  m := program d e hd he
theorem machine_alphabet_finite (d e : Nat) (hd : 0 < d) (he : 0 < e) :
    ∀ k, Finite ((machine d e hd he).Γ k) := fun _ => inferInstanceAs (Finite Bool)
end UniqueGamesTheorem.Foundations.Complexity.MachineOverlayTable
end OAI
end
-- [MOD 315] OAI.Computability.UniqueGames.Machines.MachinePaddingTable
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachinePaddingTable
open PCP MachinePaddingRows
end UniqueGamesTheorem.Foundations.Complexity.MachinePaddingTable
end
end OAI
end
-- [MOD 316] OAI.Computability.UniqueGames.Machines.MachineVertexPadding
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineVertexPadding
open Turing MachineComposition
open UniqueGamesTheorem.Foundations.PCP
open MachineCloudPadding
protected theorem Tape.enumList_getElem?_ctorIdx_eq (x : Tape) :
    Tape.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
theorem affineTapes (input output vertex edge power level fuel relation : List Bool) :
    MachineUnaryAffineAt.tapes Tape.power Tape.scratch Tape.output
      (memory input output vertex edge power level fuel relation) power [] output =
      memory input output vertex edge power level fuel relation := by
  funext k
  cases k <;> simp [MachineUnaryAffineAt.tapes, MachineCopy.forkTapes, memory]
def machine (d : Nat) (hd : 0 < d) : FinTM2 where
  K := Tape
  k₀ := .original
  k₁ := .output
  Γ := Alphabet
  Λ := Label d
  main := .splitCode .copyFirst
  σ := State Unit
  initialState := (((), false), none)
  m := program d hd
theorem alphabet_finite (d : Nat) (hd : 0 < d) : ∀ k, Finite ((machine d hd).Γ k) := by
  intro k
  exact inferInstanceAs (Finite Bool)
end UniqueGamesTheorem.Foundations.Complexity.MachineVertexPadding
end OAI
end
-- [MOD 317] OAI.Computability.UniqueGames.Machines.MachinePaddedOverlay
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachinePaddedOverlay
open Turing MachineComposition MachineCloudPadding
open PCP
variable {d : Nat}
theorem alphabet_finite (H : BaseTable) (d : Nat) (hd : 0 < d) :
    ∀ k, Finite ((machine H d hd).Γ k) := by
  intro k
  change Finite Bool
  infer_instance
theorem original_preserved (H : BaseTable) {n d : Nat} (t : PortTables.Table n d) :
    finalTapes H t (.inl .original) = PortTables.tableBits t := rfl
end UniqueGamesTheorem.Foundations.Complexity.MachinePaddedOverlay
end OAI
end
-- [MOD 318] OAI.Computability.UniqueGames.Machines.MachineCloudRankLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineCloudRank
open Turing MachineComposition MachineCloudCount
variable {σ : Type}
open UniqueGamesTheorem.Foundations.PCP
end UniqueGamesTheorem.Foundations.Complexity.MachineCloudRank
namespace UniqueGamesTheorem.Foundations.Complexity.MachineCloudSelect
open Turing MachineComposition
open MachineCloudCount (Row rowWords rowTime rowsHits tableRows)
variable {σ : Type}
protected theorem Phase.enumList_getElem?_ctorIdx_eq (x : Phase) :
    Phase.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
protected theorem Control.enumList_getElem?_ctorIdx_eq (x : Control) :
    Control.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
open UniqueGamesTheorem.Foundations.PCP
end UniqueGamesTheorem.Foundations.Complexity.MachineCloudSelect
end OAI
end
end

theorem OMA.solution : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _c0 _c1 _c2 _c3 _c4 _c5 _c6 _c7 _c8 _c9
  exact {
    t0 := OAI.UniqueGamesTheorem.Foundations.Complexity.MachinePaddedExpanderFamily.finalTapes_currentSize
  }
