import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-!
-- Source: https://github.com/openai/math/tree/main/lean/OAI/Computability/UniqueGames (Apache-2.0)
-- Credit: OpenAI; @laurilehtinen (Lean v4.33.1 skeleton block B09 H1: mods 260..292)
-/
section
open scoped Classical BigOperators
variable [_c0 : UgcCut0] [_c1 : UgcCut1] [_c2 : UgcCut2] [_c3 : UgcCut3] [_c4 : UgcCut4] [_c5 : UgcCut5] [_c6 : UgcCut6] [_c7 : UgcCut7] [_c8 : UgcCut8]
namespace OAI.UniqueGamesTheorem.Foundations.PCP.ConstraintGraph
theorem gap_eq_zero_iff : ∀ {V : Type 0} {E : Type 0} {A : Type 0} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : Fintype A] [inst_3 : Nonempty A] [Nonempty E] (G : OAI.UniqueGamesTheorem.Foundations.PCP.ConstraintGraph V E A), Iff (Eq (OAI.UniqueGamesTheorem.Foundations.PCP.ConstraintGraph.gap G) (0 : Real)) (OAI.UniqueGamesTheorem.Foundations.PCP.ConstraintGraph.Satisfiable G) := _c4.t0
end OAI.UniqueGamesTheorem.Foundations.PCP.ConstraintGraph
namespace OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle
theorem gap_eq_zero_iff : ∀ {A : Type} [inst : Fintype A] [inst_1 : Nonempty A] (G : OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle A), Iff (Eq (OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.gap G) (0 : Real)) (OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.Satisfiable G) := _c4.t1
end OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle
namespace OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle
theorem one_le_size_mul_gap : ∀ {A : Type} [inst : Fintype A] [inst_1 : Nonempty A] (G : OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle A), Not (OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.Satisfiable G) → LE.le (1 : Real) (HMul.hMul (Nat.cast (OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.size G)) (OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.gap G)) := _c4.t2
end OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle
namespace OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle
theorem size_positive : ∀ {A : Type} (G : OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle A), LT.lt (0 : Nat) (OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle.size G) := _c4.t3
end OAI.UniqueGamesTheorem.Foundations.PCP.FiniteGraph.Bundle
namespace OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRow
theorem statementPushBound_encodedBlockAt : ∀ {K Λ σ : Type} {N M : Nat} (src dst : K) (F : OAI.UniqueGamesTheorem.Foundations.Complexity.MachineFixedBlockMap.Buffer N → OAI.UniqueGamesTheorem.Foundations.Complexity.MachineFixedBlockMap.Buffer M) (exit : Option Λ), Eq (OAI.UniqueGamesTheorem.Foundations.Complexity.Runtime.statementPushBound (OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRow.encodedBlockAt (σ := σ) src dst F exit)) (HMul.hMul (2 : Nat) M) := _c5.t0
end OAI.UniqueGamesTheorem.Foundations.Complexity.PoweringMachineRow
namespace OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationIteration
theorem run_size : ∀ {X : Type 0} (step : X → X) (size : X → Nat) (C : Nat), (∀ (x : X), LE.le (size (step x)) (HMul.hMul C (size x))) → ∀ (n : Nat) (x : X), LE.le (size (OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationIteration.run step n x)) (HMul.hMul (HPow.hPow C n) (size x)) := _c7.t6
end OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationIteration
namespace OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationIteration
theorem run_size_polynomial : ∀ {X : Type 0} (step : X → X) (size : X → Nat) {C degree n : Nat}, LT.lt (0 : Nat) n → LE.le C (HPow.hPow (2 : Nat) degree) → (∀ (x : X), LE.le (size (step x)) (HMul.hMul C (size x))) → ∀ (x : X), LE.le (size (OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationIteration.run step (OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationIteration.rounds n) x)) (HMul.hMul (HPow.hPow (HMul.hMul (2 : Nat) n) degree) (size x)) := _c7.t7
end OAI.UniqueGamesTheorem.Foundations.PCP.AmplificationIteration
namespace OAI.UniqueGamesTheorem.Explicit.MachineProductPower
theorem powerTrace : ∀ {K Λ σ : Type} [inst : DecidableEq K] {exponent : Nat} (slots : Function.Embedding (OAI.UniqueGamesTheorem.Foundations.Complexity.MachineHorner.Layout (HAdd.hAdd exponent (1 : Nat))) K) (output : K), (∀ (i : OAI.UniqueGamesTheorem.Foundations.Complexity.MachineHorner.Layout (HAdd.hAdd exponent (1 : Nat))), Ne output (DFunLike.coe slots i)) → ∀ (labels : OAI.UniqueGamesTheorem.Explicit.MachineProductPower.Label exponent → Λ) (exit : Option Λ) (program : Λ → Turing.TM2.Stmt (fun (x : K) => Bool) Λ (OAI.UniqueGamesTheorem.Foundations.Complexity.MachineHorner.State σ)), (∀ (l : OAI.UniqueGamesTheorem.Explicit.MachineProductPower.Label exponent), Eq (program (labels l)) (OAI.UniqueGamesTheorem.Explicit.MachineProductPower.instruction slots output labels exit l)) → ∀ (base : K → List Bool) (radix : Nat), Eq (base (DFunLike.coe slots (Sum.inl (0 : Fin (6 : Nat))))) (OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord radix) → (∀ (i : Fin (HAdd.hAdd exponent (1 : Nat))), Eq (base (DFunLike.coe slots (Sum.inr i))) (OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord (OAI.UniqueGamesTheorem.Explicit.MachineProductPower.digits (Fin.val i)))) → OAI.UniqueGamesTheorem.Foundations.Complexity.MachineHorner.Clean slots base → Eq (base (DFunLike.coe slots (Sum.inl (3 : Fin (6 : Nat))))) List.nil → ∀ (ambient : σ) (register : Option Bool), Eq (Nat.iterate (OAI.UniqueGamesTheorem.Foundations.Complexity.MachineComposition.advance (Turing.TM2.step program)) (OAI.UniqueGamesTheorem.Explicit.MachineProductPower.steps radix exponent) (Option.some { l := Option.some (labels (Sum.inl OAI.UniqueGamesTheorem.Foundations.Complexity.MachineHorner.Label.start)), var := { fst := { fst := ambient, snd := Unit.unit }, snd := register }, stk := base })) (Option.some { l := exit, var := { fst := { fst := ambient, snd := Unit.unit }, snd := Option.none }, stk := Function.update base output (HAppend.hAppend (List.reverse (OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord (HPow.hPow radix exponent))) (base output)) }) := _c8.t0
end OAI.UniqueGamesTheorem.Explicit.MachineProductPower
-- [MOD 260] OAI.Computability.UniqueGames.Machines.MachineRepeat
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRepeat
open Turing
protected theorem ExtraTape.enumList_getElem?_ctorIdx_eq (x : ExtraTape) :
    ExtraTape.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
protected theorem Phase.enumList_getElem?_ctorIdx_eq (x : Phase) :
    Phase.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
variable (M : FinTM2) (input : M.Γ M.k₀ ≃ Bool) (output : M.Γ M.k₁ ≃ Bool)
end UniqueGamesTheorem.Foundations.Complexity.MachineRepeat
end OAI
end
-- [MOD 261] OAI.Computability.UniqueGames.Machines.MachineFiniteAlphabet
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineFiniteAlphabet
open Turing
theorem of_equiv (M : FinTM2) {α : Type} [Finite α]
    (alphabet : ∀ k, M.Γ k ≃ α) : FiniteAlphabet M := by
  intro k
  exact Finite.of_equiv α (alphabet k).symm
theorem symbols_finite (M : FinTM2) (finiteAlphabet : FiniteAlphabet M) :
    Finite (Σ k, M.Γ k) := by
  let := M.kFin
  let : ∀ k, Finite (M.Γ k) := finiteAlphabet
  infer_instance
end UniqueGamesTheorem.Foundations.Complexity.MachineFiniteAlphabet
end
end OAI
end
-- [MOD 262] OAI.Computability.UniqueGames.Machines.MachineUnaryLessAtLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineUnaryLessAt
open Turing MachineComposition
variable {K Λ σ : Type} [DecidableEq K]
def zeroTest (operand : K) (exit : Option Λ) :
    TM2.Stmt (Alphabet (K := K)) Λ (State σ) :=
  .peek operand (fun s head => (s.1, head))
    (.load (fun s => ((s.1.1, !(s.2.getD false)), none))
      (Reduction.MachineTransfer.exitAt operand exit))
theorem zeroTestTrace (operand : K) (testLabel : Λ) (exit : Option Λ)
    (program : Λ → TM2.Stmt (Alphabet (K := K)) Λ (State σ))
    (atTest : program testLabel = zeroTest operand exit)
    (base : K → List Bool) (n : Nat) (suffix : List Bool)
    (word : base operand = encodeWord n ++ suffix)
    (ambient : σ) (flag : Bool) (register : Option Bool) :
    (advance (TM2.step program))^[1]
      (some ⟨some testLabel, ((ambient, flag), register), base⟩) =
      some ⟨exit, ((ambient, decide (n = 0)), none), base⟩ := by
  change some (TM2.stepAux (program testLabel) _ _) = _
  rw [atTest]
  cases n <;> cases exit <;>
    simp [zeroTest, TM2.stepAux, word, encodeWord, List.replicate_succ,
      Reduction.MachineTransfer.exitAt]
end UniqueGamesTheorem.Foundations.Complexity.MachineUnaryLessAt
namespace UniqueGamesTheorem.Foundations.Complexity.PCPIterationMachine
open Turing
open MachineCountedLoop
variable {K Λ σ : Type} [DecidableEq K]
end UniqueGamesTheorem.Foundations.Complexity.PCPIterationMachine
end OAI
end
-- [MOD 263] OAI.Computability.UniqueGames.Machines.MachineInitialHeaders
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineInitialHeaders
open Turing
open Reduction.MachineTransfer
open Reduction.MachineSubstitution
open MachineCopy
variable {K Λ σ : Type} [DecidableEq K]
omit [DecidableEq K] in
theorem prefixScan_pushBound (source scratch output : K) (scale : ℕ) (again restore : Λ) :
    Runtime.statementPushBound (prefixScan (σ := σ) source scratch output scale again restore) =
      scale + 1 := by
  simp only [prefixScan, Runtime.statementPushBound, statementPushBound_pushWord,
    List.length_replicate]
  omega
end UniqueGamesTheorem.Foundations.Complexity.MachineInitialHeaders
end
end OAI
end
-- [MOD 264] OAI.Computability.UniqueGames.PCP.PreprocessingInternalRows
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.PreprocessingInternalRows
open DegreeReplacement PreprocessingCloudIndex PreprocessingRegularTables
variable (t : GraphTables.Table) (padding : Fin t.vertices → Nat) {q : Nat}
variable (tables : ∀ v, ExpanderTables.Table (cloudSize t v + padding v) q)
@[simp] theorem row_tail_original (v : Fin t.vertices) (x : Cloud (GraphTables.semantics t) v)
    (p : Fin q) :
    (row t padding tables v (paddedOld t padding v x) p).tail.val = x.val.val := by
  rw [row_tail]
  rfl
@[simp] theorem row_tail_dummy (v : Fin t.vertices) (j : Fin (padding v)) (p : Fin q) :
    (row t padding tables v (paddedNew t padding v j) p).tail.val =
      t.darts + PreprocessingPaddingOffsets.offset padding v.val + j.val := by
  rw [row_tail]
  exact PreprocessingPaddingOffsets.vertexOrder_dummy_val t padding v j
theorem rowWords_eq (v : Fin t.vertices) (x : PaddedCloud t padding v) (p : Fin q) :
    GraphTables.rowWords (row t padding tables v x p) =
      [(vertexOrder t padding x.val).val,
        (q + 1) * selectedIndex t padding v (localStep t padding tables v x p).1 +
          (localStep t padding tables v x p).2.val] ++
        GraphTables.relationWords equalityRelation := by
  unfold GraphTables.rowWords
  rw [row_tail, row_reverse_selectedIndex, row_relation]
end UniqueGamesTheorem.Foundations.PCP.PreprocessingInternalRows
end
end OAI
end
-- [MOD 265] OAI.Computability.UniqueGames.Machines.MachineAppendAt
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineAppendAt
open Turing
variable {K Λ σ β : Type} [DecidableEq K]
@[simp] theorem appendTapes_source (source destination : K)
    (distinct : source ≠ destination) (base : K → List β) :
    appendTapes source destination base source = [] := by
  simp [appendTapes, distinct]
@[simp] theorem appendTapes_destination (source destination : K) (base : K → List β) :
    appendTapes source destination base destination = base destination ++ base source := by
  simp [appendTapes]
theorem appendTapes_other (source destination k : K)
    (notSource : k ≠ source) (notDestination : k ≠ destination) (base : K → List β) :
    appendTapes source destination base k = base k := by
  simp [appendTapes, Reduction.MachineTransfer.tapesAt, notSource, notDestination]
theorem appendTapes_scratch (source destination scratch : K)
    (sourceScratch : source ≠ scratch) (destinationScratch : destination ≠ scratch)
    (base : K → List β) (scratchEmpty : base scratch = []) :
    appendTapes source destination base scratch = [] := by
  rw [appendTapes_other source destination scratch (Ne.symm sourceScratch)
    (Ne.symm destinationScratch) base, scratchEmpty]
end UniqueGamesTheorem.Foundations.Complexity.MachineAppendAt
end
end OAI
end
-- [MOD 266] OAI.Computability.UniqueGames.Machines.MachineCanonicalOutputLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineCanonicalOutput
open Turing MachineComposition
section Structural
variable {K Λ Λ' σ : Type} [DecidableEq K]
end Structural
variable {K Λ σ : Type} [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ]
end UniqueGamesTheorem.Foundations.Complexity.MachineCanonicalOutput
namespace UniqueGamesTheorem.Foundations.Complexity.MachineTableRows
open Turing
open PCP.GraphTables
protected theorem Label.enumList_getElem?_ctorIdx_eq (x : Label) :
    Label.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
variable {K Λ σ : Type} [DecidableEq K]
theorem outputFrame (base : K → List Bool) (output k : K) (hk : k ≠ output)
    (bits : List Bool) :
    Function.update base output (base output ++ bits) k = base k := by
  simp [hk]
end UniqueGamesTheorem.Foundations.Complexity.MachineTableRows
namespace UniqueGamesTheorem.Foundations.Complexity.MachineDummyRows
open Turing
open PCP.GraphTables
open Reduction.MachineSubstitution (pushWord stepAux_pushWord)
variable {σ : Type}
theorem graphRows_length {n m : Nat} (v : Fin n) (e count : Nat) (h : e + count ≤ m) :
    (graphRows v e count h).length = count := by
  induction count generalizing e with
  | zero => rfl
  | succ count ih => simp [graphRows, ih]
theorem dummyRows_length {n : Nat} (d : Nat) (v : Fin n) :
    (dummyRows d v).length = d := graphRows_length _ _ _ _
end UniqueGamesTheorem.Foundations.Complexity.MachineDummyRows
end OAI
end
-- [MOD 267] OAI.Computability.UniqueGames.Machines.MachinePaddingRowsLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachinePaddingRows
open Turing MachineComposition
protected theorem Control.enumList_getElem?_ctorIdx_eq (x : Control) :
    Control.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
end UniqueGamesTheorem.Foundations.Complexity.MachinePaddingRows
namespace UniqueGamesTheorem.Foundations.Complexity.MachinePaddingBounds
end UniqueGamesTheorem.Foundations.Complexity.MachinePaddingBounds
namespace UniqueGamesTheorem.Foundations.Complexity.MachinePaddingCertificate
open MachinePaddingRows
end UniqueGamesTheorem.Foundations.Complexity.MachinePaddingCertificate
end OAI
end
-- [MOD 268] OAI.Computability.UniqueGames.PCP.PreprocessingPaddingWords
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.PreprocessingPaddingWords
open Complexity PortTables
variable {n m d : Nat}
end UniqueGamesTheorem.Foundations.PCP.PreprocessingPaddingWords
end
end OAI
end
-- [MOD 269] OAI.Computability.UniqueGames.PCP.PreprocessingRegularWords
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.PCP.PreprocessingRegularWords
open DegreeReplacement PreprocessingCloudIndex PreprocessingRegularTables Complexity
open scoped BigOperators
variable (t : GraphTables.Table) (padding : Fin t.vertices → Nat) {q : Nat}
variable (tables : ∀ v, ExpanderTables.Table (cloudSize t v + padding v) q)
theorem actualRow_internal (v : Fin t.vertices) (x : PaddedCloud t padding v) (p : Fin q) :
    actualRow t padding tables x.val (.inl p) =
      PreprocessingInternalRows.row t padding tables v x p := rfl
end UniqueGamesTheorem.Foundations.PCP.PreprocessingRegularWords
end OAI
end
-- [MOD 270] OAI.Computability.UniqueGames.PCP.RawInitialTablesLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.PCP.RawInitialTables
open Target GraphTables
theorem table_vertices_positive (F : Formula) : 0 < (table F).vertices := by
  rw [table_vertices]; omega
theorem initial_rejection (F : Formula) (unsat : ¬ F.Satisfiable)
    (labeling : Fin (table F).vertices → GraphTables.Label) :
    1 ≤ (GraphTables.semantics (table F)).rejectionCount labeling :=
  ConstraintGraph.rejectionCount_positive _
    (fun h => unsat ((table_satisfiable_iff F).mp h)) labeling
end UniqueGamesTheorem.Foundations.PCP.RawInitialTables
namespace UniqueGamesTheorem.Foundations.PCP.RawInitialMachineBudget
open Target Complexity
end UniqueGamesTheorem.Foundations.PCP.RawInitialMachineBudget
namespace UniqueGamesTheorem.Foundations.PCP.RawInitialRows
open Target GraphTables RawInitialTables
@[simp] theorem relationWordsFor_length (signs : Signs) (slot : Slot) (orientation : Bool) :
    (relationWordsFor signs slot orientation).length = 4096 := by
  exact relationWords_length _
end UniqueGamesTheorem.Foundations.PCP.RawInitialRows
namespace UniqueGamesTheorem.Foundations.PCP.RoundTables
theorem size_positive (input : Input) : 0 < size input :=
  input.property.trans_le (Nat.le_add_left _ _)
theorem gap_eq_zero_iff (input : Input) : gap input = 0 ↔ Satisfiable input :=
  (GraphTables.semantics input.val).gap_eq_zero_iff
end UniqueGamesTheorem.Foundations.PCP.RoundTables
namespace UniqueGamesTheorem.Foundations.PCP.RoundTableGap
open RoundTables
open PoweringWalks SpectralReturn
variable (H : BaseTable)
  (certificate : SpectralCertificate (ExpanderTables.graph H) (1 / 100 : ℝ))
include certificate
end UniqueGamesTheorem.Foundations.PCP.RoundTableGap
end OAI
end
-- [MOD 271] OAI.Computability.UniqueGames.PCP.PreprocessingRegularLoopWordsLemmas
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.PreprocessingRegularLoopWords
@[simp] theorem blocksSuffix_zero {n : Nat} (f : Fin n → List Bool) :
    blocksSuffix f 0 = (List.ofFn f).flatten := by
  simp only [blocksSuffix, List.drop_zero]
@[simp] theorem blocksSuffix_all {n : Nat} (f : Fin n → List Bool) :
    blocksSuffix f n = [] := by
  have h : (List.ofFn f).drop n = [] := by
    simpa only [List.length_ofFn] using (List.drop_length (l := List.ofFn f))
  exact congrArg List.flatten h
theorem blocksSuffix_succ {n : Nat} (f : Fin n → List Bool) (k : Nat) (h : k < n) :
    blocksSuffix f k = f ⟨k, h⟩ ++ blocksSuffix f (k + 1) := by
  unfold blocksSuffix
  rw [List.drop_eq_getElem_cons
    (show k < (List.ofFn f).length by simpa only [List.length_ofFn] using h)]
  simp only [List.flatten_cons, List.getElem_ofFn]
end UniqueGamesTheorem.Foundations.PCP.PreprocessingRegularLoopWords
end
section
namespace UniqueGamesTheorem.Foundations.PCP.PreprocessingRegularBounds
open PreprocessingRegularTables PreprocessingRegularWords PreprocessingRegularLoopWords
open UniqueGamesTheorem.Foundations.Complexity
open scoped BigOperators
variable (t : GraphTables.Table) (p : Fin t.vertices → Nat) {q : Nat}
variable (tables : ∀ v, ExpanderTables.Table (PreprocessingCloudIndex.cloudSize t v + p v) q)
theorem visits_le_input :
    t.darts + t.vertices + (∑ v, padding t v) + 1 ≤
      (ExpanderFamily.growth + 1) * PreprocessingMachineBounds.inputLength t + 1 := by
  have hv := PreprocessingMachineBounds.regularVertices_le_input t
  have hn := GraphTables.vertices_le_tableBits_length t
  change t.vertices ≤ PreprocessingMachineBounds.inputLength t at hn
  unfold vertexCount at hv
  rw [Nat.add_mul, one_mul]
  omega
theorem sum_body_costs_le (old : Fin t.darts → Nat) (owners : Fin t.vertices → Nat)
    (dummy : ∀ v : Fin t.vertices, Fin (padding t v) → Nat) (setup cap : Nat)
    (hs : setup ≤ cap) (ho : ∀ e, old e ≤ cap) (hv : ∀ v, owners v ≤ cap)
    (hd : ∀ v j, dummy v j ≤ cap) :
    setup + (∑ e, old e) + (∑ v, owners v) + (∑ v, ∑ j, dummy v j) ≤
      ((ExpanderFamily.growth + 1) * PreprocessingMachineBounds.inputLength t + 1) * cap := by
  have hOld : (∑ e, old e) ≤ t.darts * cap := by
    simpa using Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => ho e)
  have hOwners : (∑ v, owners v) ≤ t.vertices * cap := by
    simpa using Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hv v)
  have hDummy : (∑ v, ∑ j, dummy v j) ≤ (∑ v, padding t v) * cap := by
    calc
      _ ≤ ∑ v, padding t v * cap := by
        apply Finset.sum_le_sum
        intro v _
        simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hd v j)
      _ = _ := (Finset.sum_mul ..).symm
  calc
    _ ≤ (t.darts + t.vertices + (∑ v, padding t v) + 1) * cap := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, one_mul]
      omega
    _ ≤ _ := Nat.mul_le_mul_right cap (visits_le_input t)
end UniqueGamesTheorem.Foundations.PCP.PreprocessingRegularBounds
end
section
namespace UniqueGamesTheorem.Foundations.PCP.RawInitialMachineModel
open Turing Complexity Hastad
end UniqueGamesTheorem.Foundations.PCP.RawInitialMachineModel
end
end OAI
end
-- [MOD 272] OAI.Computability.UniqueGames.PCP.RawInitialMachinePhases
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.PCP.RawInitialMachinePhases
open Turing Complexity RawInitialMachineModel
end UniqueGamesTheorem.Foundations.PCP.RawInitialMachinePhases
end OAI
end
-- [MOD 273] OAI.Computability.UniqueGames.PCP.RawInitialMachineReadClause
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.PCP.RawInitialMachineReadClause
open Turing Complexity Hastad RawInitialMachineModel
@[simp] theorem recordTapes_field {n : ℕ} (base : Tape → List Bool)
    (c : Target.Clause n) (suffix : List Bool) (j : Fin 6) :
    recordTapes base c suffix (.field j) = encodeWord (fieldValue c j) := rfl
theorem recordTapes_other {n : ℕ} (base : Tape → List Bool)
    (c : Target.Clause n) (suffix : List Bool) (k : Tape)
    (hi : k ≠ .input) (hf : ∀ j, k ≠ .field j) :
    recordTapes base c suffix k = base k := by
  cases k <;> try rfl
  · exact (hi rfl).elim
  · exact (hf _ rfl).elim
@[simp] theorem recordTapes_name {n : ℕ} (base : Tape → List Bool)
    (c : Target.Clause n) (suffix : List Bool) (j : Fin 3) :
    recordTapes base c suffix (.field (nameField j)) =
      encodeWord ((c)[j].variableIndex.val) := by
  fin_cases j <;> rfl
end UniqueGamesTheorem.Foundations.PCP.RawInitialMachineReadClause
end OAI
end
-- [MOD 274] OAI.Computability.UniqueGames.PCP.RawInitialMachineCleanup
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.PCP.RawInitialMachineCleanup
open Turing Complexity RawInitialMachineModel RawInitialMachineReadClause
end UniqueGamesTheorem.Foundations.PCP.RawInitialMachineCleanup
end OAI
end
-- [MOD 275] OAI.Computability.UniqueGames.PCP.RawInitialMachineStart
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.PCP.RawInitialMachineStart
open Turing Complexity Hastad RawInitialMachineModel
end UniqueGamesTheorem.Foundations.PCP.RawInitialMachineStart
end OAI
end
-- [MOD 276] OAI.Computability.UniqueGames.PCP.RawInitialMachineLoopData
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.RawInitialMachineLoopData
open Target Complexity RawInitialMachineModel
theorem decrement_counter (n i remaining : Nat) (input reversed : List Bool) :
    Function.update (loopTapes n i (remaining + 1) input reversed)
      Tape.counter (encodeWord remaining) = loopTapes n i remaining input reversed := by
  funext tape
  cases tape <;> simp [loopTapes]
theorem increment_index (n i remaining : Nat) (input reversed : List Bool) :
    Function.update (loopTapes n i remaining input reversed)
      Tape.index (true :: encodeWord i) = loopTapes n (i + 1) remaining input reversed := by
  funext tape
  cases tape <;> simp [loopTapes, encodeWord, List.replicate_succ]
end UniqueGamesTheorem.Foundations.PCP.RawInitialMachineLoopData
end
end OAI
end
-- [MOD 277] OAI.Computability.UniqueGames.PCP.RawInitialMachineRows
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.PCP.RawInitialMachineRows
open Turing Complexity RawInitialMachineModel RawInitialMachinePhases
-- attribute [local irreducible] relationOutput RawInitialRows.relationWordsFor
theorem outputTapes_other (base : Tape → List Bool) (bits : List Bool)
    (tape : Tape) (h : tape ≠ .reversed) : outputTapes base bits tape = base tape := by
  simp [outputTapes, h]
end UniqueGamesTheorem.Foundations.PCP.RawInitialMachineRows
end OAI
end
-- [MOD 278] OAI.Computability.UniqueGames.PCP.RawInitialMachineBody
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.RawInitialMachineBody
open Turing Target Complexity RawInitialMachineModel RawInitialMachineLoopData
open RawInitialMachineReadClause RawInitialMachineRows RawInitialMachineBudget
end UniqueGamesTheorem.Foundations.PCP.RawInitialMachineBody
end
end OAI
end
-- [MOD 279] OAI.Computability.UniqueGames.PCP.RawInitialMachineFinish
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.RawInitialMachineFinish
open Turing Complexity RawInitialMachineModel RawInitialMachinePhases
end UniqueGamesTheorem.Foundations.PCP.RawInitialMachineFinish
end
end OAI
end
-- [MOD 280] OAI.Computability.UniqueGames.PCP.RawInitialMachineLoop
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.RawInitialMachineLoop
open Turing Target Complexity RawInitialMachineModel RawInitialMachineLoopData
open RawInitialMachineBudget RawInitialMachineBody RawInitialMachineFinish
end UniqueGamesTheorem.Foundations.PCP.RawInitialMachineLoop
end
end OAI
end
-- [MOD 281] OAI.Computability.UniqueGames.PCP.MachineRawInitialTable
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.MachineRawInitialTable
open Turing Target Complexity RawInitialMachineModel RawInitialMachineLoopData
open RawInitialMachineBudget RawInitialMachineLoop
end UniqueGamesTheorem.Foundations.PCP.MachineRawInitialTable
end
end OAI
end
-- [MOD 282] OAI.Computability.UniqueGames.PCP.TableIteration
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.TableIteration
open RoundTables
open Target Complexity
theorem sizeFactor_le_power : sizeFactor ≤ 2 ^ polynomialDegree :=
  degreeData.property
theorem run_size (H : BaseTable) (n : Nat) (input : Input) :
    size (run H n input) ≤ sizeFactor ^ n * size input :=
  AmplificationIteration.run_size (step H) size sizeFactor (step_size H) n input
theorem output_size (H : BaseTable) (F : Formula) :
    size (output H F) ≤ (2 * size (initial F)) ^ polynomialDegree * size (initial F) :=
  AmplificationIteration.run_size_polynomial (step H) size (size_positive (initial F))
    sizeFactor_le_power (step_size H) (initial F)
theorem initial_size_le (F : Formula) : size (initial F) ≤ 7 * (formulaBits F).length :=
  RawInitialMachineBudget.graph_size_bound F
theorem output_size_le_input (H : BaseTable) (F : Formula) :
    (outputTable H F).vertices + (outputTable H F).darts ≤
      (14 * (formulaBits F).length) ^ polynomialDegree * (7 * (formulaBits F).length) := by
  rw [← output_val]
  have h := initial_size_le F
  exact (output_size H F).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h)
theorem tableSizePolynomial_eval (N : Nat) :
    tableSizePolynomial.eval N = (14 * N) ^ polynomialDegree * (7 * N) := by
  unfold tableSizePolynomial; exact (fun d : Nat => by simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] : ∀ d : Nat, ((Polynomial.C 14 * Polynomial.X) ^ d * (Polynomial.C 7 * Polynomial.X)).eval N = (14 * N) ^ d * (7 * N)) polynomialDegree
theorem output_bits_le (H : BaseTable) (F : Formula) :
    (GraphTables.tableBits (outputTable H F)).length ≤ tableBitsPolynomial.eval (formulaBits F).length := by
  rw [tableBitsPolynomial, Polynomial.eval_comp, tableSizePolynomial_eval]
  exact GraphTableComplexity.bits_le_of_size_le _ (output_size_le_input H F)
noncomputable def formulaBitsPolynomial : Polynomial Nat :=
  FinalTableFormula.sizePolynomial.comp tableBitsPolynomial
theorem gapMap_bits_le (H : BaseTable) (F : Formula) :
    (formulaBits (gapMap H F)).length ≤ formulaBitsPolynomial.eval (formulaBits F).length := by
  rw [formulaBitsPolynomial, Polynomial.eval_comp]
  exact (FinalTableFormula.formulaBits_length_le_polynomial (outputTable H F)).trans
    (MachineComposition.natPolynomial_eval_mono _ (output_bits_le H F))
end UniqueGamesTheorem.Foundations.PCP.TableIteration
end
end OAI
end
-- [MOD 283] OAI.Computability.UniqueGames.Machines.GraphIterationBoundsLemmas
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.GraphIterationBounds
open PCP RoundTables
end UniqueGamesTheorem.Foundations.Complexity.GraphIterationBounds
namespace UniqueGamesTheorem.Foundations.Complexity.MachineTableIteration
open Turing PCP RoundTables GraphIterationBounds
variable (H : BaseTable)
  (body : TM2ComputableInPolyTime GraphTables.tableBits GraphTables.tableBits (build H))
end UniqueGamesTheorem.Foundations.Complexity.MachineTableIteration
namespace UniqueGamesTheorem.Foundations.Complexity.TableIterationFiniteAlphabet
open PCP MachineFiniteAlphabet
variable (H : RoundTables.BaseTable)
  (body : Turing.TM2ComputableInPolyTime GraphTables.tableBits GraphTables.tableBits
    (RoundTables.build H))
  (finiteBody : FiniteAlphabet body.tm)
include finiteBody
end UniqueGamesTheorem.Foundations.Complexity.TableIterationFiniteAlphabet
end OAI
end
-- [MOD 284] OAI.Computability.UniqueGames.Machines.MachineCeilingPower
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineCeilingPower
open Turing
open MachineComposition
open UniqueGamesTheorem.Foundations.PCP
protected theorem Tape.enumList_getElem?_ctorIdx_eq (x : Tape) :
    Tape.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
protected theorem Label.enumList_getElem?_ctorIdx_eq (x : Label) :
    Label.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
variable {σ : Type}
end UniqueGamesTheorem.Foundations.Complexity.MachineCeilingPower
end OAI
end
-- [MOD 285] OAI.Computability.UniqueGames.Machines.MachineCloudCount
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineCloudCount
open Turing
open MachineComposition
protected theorem Tape.enumList_getElem?_ctorIdx_eq (x : Tape) :
    Tape.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
variable {Λ σ : Type}
open UniqueGamesTheorem.Foundations.PCP
end UniqueGamesTheorem.Foundations.Complexity.MachineCloudCount
end OAI
end
-- [MOD 286] OAI.Computability.UniqueGames.Machines.MachineCloudPadding
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineCloudPadding
open Turing
open MachineComposition
open UniqueGamesTheorem.Foundations.PCP
namespace Placement
variable {K K' Λ Λ' σ : Type}
variable [DecidableEq K] [DecidableEq K']
end Placement
protected theorem Tape.enumList_getElem?_ctorIdx_eq (x : Tape) :
    Tape.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
@[simp] theorem countMemory (a b c d e f g h i j : List Bool) :
    Placement.tapes countView (MachineCloudCount.memory a d b e c f)
      (memory a b c d e f g h i j) = memory a b c d e f g h i j := by
  funext k; cases k <;> rfl
@[simp] theorem powerMemory (a b c d e f g h i j : List Bool) :
    Placement.tapes powerView (MachineCeilingPower.memory c d g e h i f j)
      (memory a b c d e f g h i j) = memory a b c d e f g h i j := by
  funext k; cases k <;> rfl
variable {σ : Type}
theorem count_add_padding (k : Nat) : k + padding k = PreprocessingLevels.cloudPaddedSize k := by
  have h := (PreprocessingLevels.cloudPaddedSize_bounds k).1
  unfold padding
  omega
end UniqueGamesTheorem.Foundations.Complexity.MachineCloudPadding
end OAI
end
-- [MOD 287] OAI.Computability.UniqueGames.PCP.PreprocessingLazyWords
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.PCP.PreprocessingLazyWords
open PortTables GraphTables PreprocessingOverlayTables
open UniqueGamesTheorem.Foundations.Complexity
variable {n d : Nat}
theorem stayRow_words (v : Fin n) (p : Fin d) :
    rowWords (stayRow d v p) =
      [v.val, 2 * d * v.val + p.val] ++ List.replicate 4096 1 := by
  rw [rowWords, stayRow_reverse_val]
  exact congrArg (fun words => [v.val, 2 * d * v.val + p.val] ++ words) relationWords_true
theorem vertexRows_length (table : PortTables.Table n d) (v : Fin n) :
    (vertexRows table v).length = 2 * d := by
  simp only [vertexRows, List.length_append, List.length_ofFn]
  omega
theorem vertexRows_words (table : PortTables.Table n d) (v : Fin n) :
    (vertexRows table v).flatMap rowWords =
      (List.ofFn fun p : Fin d =>
        [v.val, 2 * d * v.val + p.val] ++ List.replicate 4096 1).flatten ++
      (List.ofFn fun p : Fin d =>
        [v.val, reverseMap d (row table v p).reverseIndex.val] ++
          relationWords (row table v p).relation).flatten := by
  have hs : rowWords ∘ stayRow d v = fun p : Fin d =>
      [v.val, 2 * d * v.val + p.val] ++ List.replicate 4096 1 := by
    funext p
    exact stayRow_words v p
  have hm : rowWords ∘ moveRow table v = fun p : Fin d =>
      [v.val, reverseMap d (row table v p).reverseIndex.val] ++
        relationWords (row table v p).relation := by
    funext p
    exact moveRow_words table v p
  simp only [vertexRows, List.flatMap_def, List.map_append, List.map_ofFn,
    List.flatten_append]
  rw [hs, hm]
end UniqueGamesTheorem.Foundations.PCP.PreprocessingLazyWords
end
end OAI
end
-- [MOD 288] OAI.Computability.UniqueGames.Machines.MachineLazyCodec
section
namespace OAI
section
namespace UniqueGamesTheorem.Foundations.Complexity.MachineLazyCodec
open PCP.GraphTables PCP.PreprocessingLazyWords
end UniqueGamesTheorem.Foundations.Complexity.MachineLazyCodec
end
end OAI
end
-- [MOD 289] OAI.Computability.UniqueGames.Machines.MachinePortReindex
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachinePortReindex
open Turing MachineComposition
open Reduction.MachineSubstitution (pushWord stepAux_pushWord)
variable {K Λ A : Type} [DecidableEq K]
theorem steps_le_encodedLength (d j : Nat) :
    steps d j ≤ 6 * (encodeWord j).length + 5 := by
  have h := steps_le d j
  rw [encodeWord_length]
  omega
end UniqueGamesTheorem.Foundations.Complexity.MachinePortReindex
end OAI
end
-- [MOD 290] OAI.Computability.UniqueGames.Machines.MachineRegularOriginalRow
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineRegularOriginalRow
open Turing MachineComposition
open PCP PCP.GraphTables PCP.PreprocessingRegularTables
theorem relationCopy_pushBound {K Λ σ : Type} (src dst : K) (exit : Option Λ) :
    Runtime.statementPushBound (relationCopyAt (σ := σ) src dst exit) = 8192 := by
  rw [relationCopyAt, MachineStateEquiv.statementPushBound,
    PoweringMachineRow.statementPushBound_encodedBlockAt]
section Execution
variable {Λ σ : Type}
end Execution
end UniqueGamesTheorem.Foundations.Complexity.MachineRegularOriginalRow
end OAI
end
-- [MOD 291] OAI.Computability.UniqueGames.Machines.MachineLazyRows
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineLazyRows
open Turing MachineComposition PCP.GraphTables
open PCP.PreprocessingLazyWords (reverseMap moveRow moveRow_words)
variable {K Λ A : Type} [DecidableEq K]
end UniqueGamesTheorem.Foundations.Complexity.MachineLazyRows
end OAI
end
-- [MOD 292] OAI.Computability.UniqueGames.Machines.MachineTableSplit
section
namespace OAI
namespace UniqueGamesTheorem.Foundations.Complexity.MachineTableSplit
open Turing MachineComposition
protected theorem Label.enumList_getElem?_ctorIdx_eq (x : Label) :
    Label.enumList[x.ctorIdx]? = some x := by
  cases x <;> rfl
@[simp] theorem resultTapes_original (n m : Nat) (rowsBits : List Bool) :
    resultTapes n m rowsBits 0 = encodeWords [n, m] ++ rowsBits := by
  simp [resultTapes, tapes]
@[simp] theorem resultTapes_vertices (n m : Nat) (rowsBits : List Bool) :
    resultTapes n m rowsBits 3 = encodeWord n := by simp [resultTapes, tapes]
@[simp] theorem resultTapes_darts (n m : Nat) (rowsBits : List Bool) :
    resultTapes n m rowsBits 4 = encodeWord m := by simp [resultTapes, tapes]
end UniqueGamesTheorem.Foundations.Complexity.MachineTableSplit
end OAI
end
end

theorem OMA.solution : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro _c0 _c1 _c2 _c3 _c4 _c5 _c6 _c7 _c8
  exact {
    t0 := OAI.UniqueGamesTheorem.Foundations.PCP.RoundTables.gap_eq_zero_iff
  }
