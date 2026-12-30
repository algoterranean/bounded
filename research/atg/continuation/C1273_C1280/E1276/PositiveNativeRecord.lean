import PaperIIControllerStageCompile1067
import PaperIIDynamicConfigIndexFull
import PaperIICanonicalTraceCropFull

/-! Composition of the pinned actual variable-code positive compiler and
actual chronological/cropped record producers. The outer input carries
a legal native search code, literal virtual input, genuine raw SAT
formula, and unary simulation budget. The assignment is generated in
the compiled computation; it is not supplied to the outer compiler. -/
set_option maxHeartbeats 1800000
namespace ATG.PaperII.PositiveNativeRecord1276
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMWordCompFull PCMTraceDims ConePack Loader
open CanonicalRecords CanonicalBounded FairProducer SourceModel
open CanonicalClockNative (U)
open FiniteList DynamicStages
noncomputable section

def input (H:Code) (x F:Word) (B:Nat):Word:=
  encode [markedCode .search H,x,F,U B]

def compilerArg:Word→Word:=packFields [nth 0,nth 1]
theorem compilerArg_rep:WRep compilerArg:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl <;> exact nth_rep _

def compiler (w:Word):Word:=ControllerStageCompile1067.pos (compilerArg w)
theorem compiler_rep:WRep compiler:=
  wordComp _ _ ControllerStageCompile1067.pos_rep compilerArg_rep

theorem compilerArg_exact (H:Code) (x F:Word) (B:Nat):
    compilerArg (input H x F B)=ControllerNormalizeAddress1067.ctx H x:=by
  unfold compilerArg packFields
  simp only [List.map_cons,List.map_nil]
  rw [show nth 0 (input H x F B)=markedCode .search H from nth_encode _ _ (by simp),
      show nth 1 (input H x F B)=x from nth_encode _ _ (by simp)]
  rfl

theorem compiler_exact (H:Code) (x F:Word) (B:Nat) (hH:Legal .search H):
    compiler (input H x F B)=markedCode .decision (DynamicPositive.code H x):=by
  rw [compiler,compilerArg_exact]
  exact ControllerStageCompile1067.pos_exact H x hH

def recordArg:Word→Word:=packFields [compiler,nth 2,nth 3]
theorem recordArg_rep:WRep recordArg:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact compiler_rep
  · exact nth_rep _
  · exact nth_rep _

theorem recordArg_exact (H:Code) (x F:Word) (B:Nat) (hH:Legal .search H):
    recordArg (input H x F B)=DynamicTraceAssembly.input (DynamicPositive.code H x) F B:=by
  unfold recordArg packFields
  simp only [List.map_cons,List.map_nil,compiler_exact _ _ _ _ hH]
  rw [show nth 2 (input H x F B)=F from nth_encode _ _ (by simp),
      show nth 3 (input H x F B)=U B from nth_encode _ _ (by simp)]
  rfl

def actualFull (H:Code) (x F:Word) (B:Nat):Word:=
  let A:=DynamicPositive.code H x
  data A.q F B (traceWord A F B) 0

/-- One fixed native represented word function of variable H, x, F and
explicit unary B produces the exact original entire positive compiler
trace, not an interpreter's trace and not a fabricated answer row. -/
theorem actualFull_native : ∃ p:Word→Word,WRep p ∧
    ∀ H x F B, Legal .search H → p (input H x F B)=actualFull H x F B :=by
  obtain ⟨f,hf,he⟩:=DynamicConfigIndexFull.actualRowAt_native
  refine ⟨fun w=>DynamicTraceAssembly.full f (recordArg w),
    wordComp _ _ (DynamicTraceAssembly.full_rep f hf) recordArg_rep,?_⟩
  intro H x F B hH
  rw [recordArg_exact _ _ _ _ hH,DynamicTraceAssembly.full_exact f he _ _ _
    (DynamicPositive.code_legal H x hH)]
  rfl

/-- Actual full record data, together with code, first-terminal unary
time and cropped canonical trace, all in one ordinary native output. -/
theorem record_native :
  ∃ p:Word→Word,WRep p ∧ ∀ H x F B,Legal .search H →
    let A:=DynamicPositive.code H x
    p (input H x F B)=encode [markedCode .decision A,actualFull H x F B,
      U (boundedTime A F B),traceAt A F B] :=by
  obtain ⟨f,hf,he⟩:=actualFull_native
  let t:=fun w=>CanonicalTimeNative.timeWord .decision (f w)
  let c:=fun w=>CanonicalTraceCrop.crop (f w)
  have ht:WRep t:=wordComp _ _ (CanonicalTimeNative.timeWord_rep .decision) hf
  have hc:WRep c:=wordComp _ _ CanonicalTraceCrop.crop_rep hf
  refine ⟨packFields [compiler,f,t,c],?_,?_⟩
  · apply packFields_rep
    intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl
    · exact compiler_rep
    · exact hf
    · exact ht
    · exact hc
  · intro H x F B hH
    simp only [packFields,List.map_cons,List.map_nil,compiler_exact _ _ _ _ hH,he _ _ _ _ hH,
      t,c]
    unfold actualFull
    rw [CanonicalTimeNative.timeWord_exact _ _ _ (DynamicPositive.code_legal H x hH),
      CanonicalTraceCrop.crop_exact _ _ _ (DynamicPositive.code_legal H x hH)]
    rfl

/-- A genuine run with live predecessors and terminal endpoint yields the
exact first terminal, without assuming SAT correctness or a certificate. -/
theorem boundedTime_of_ready (A:Code) (F:Word) (B:Nat) (r:CheckReport)
    (hr:checkReady A F B r) (ht:r.ticks≤B):
    boundedTime A F B=r.ticks:=by
  let G:=step .decision (some A) F
  let c:=initial .decision (some A) B
  have hm (i:Nat) (hi:i≤r.ticks):
      iterate G c i=(tr A F c r.ticks).getD i c:=by
    rw [iterate_chain]
    unfold tr
    exact (makeChain_getD_at _ _ _ _ _ hi).symm
  have hlast:iterate G c r.ticks=r.last:=by
    rw [hm _ (Nat.le_refl _)]
    exact hr.2.1.1
  have htend:A.q≤(iterate G c r.ticks).state:=by
    rw [hlast]
    rcases hr.2.2 with h|h
    · omega
    · have hstate:=h.1; omega
  have hlive:∀ i<r.ticks,(iterate G c i).state<A.q:=by
    intro i hi
    rw [hm _ (by omega)]
    exact hr.2.1.2 i hi
  have hfirst:firstTerminal G A.q c B=some r.ticks:=
    (firstTerminal_exact _ _ _ _ _).mpr ⟨ht,htend,hlive⟩
  unfold boundedTime
  change (firstTerminal G A.q c B).getD 0=_
  rw [hfirst]
  rfl

/-- Actual normalized candidate computation gives first-terminal time
and exact SAT-verifier verdict, with an explicit sufficient budget. -/
theorem exact_generated_terminal (H:Code) (x F:Word) (B t:Nat) (z:Config)
    (hH:Legal .search H)
    (hr:NormalizedSearch.sourceRun H x (initial .search (some H) B) t z)
    (hs:H.q≤z.state) (hB:t<B)
    (hBudget:4*t+7+(1+F.length*(t+2)+t+F.length+4)≤B):
    let A:=DynamicPositive.code H x
    let r:=DynamicPositive.report H x F B t z.output
    boundedTime A F B=r.ticks ∧
      (checkOK A r ↔ RawParser.verify (mark F) (mark z.output)=true) ∧
      checkPackedTrace .decision (markedCode .decision A) (mark F) r.ticks
        (traceAt A F B)=true :=by
  intro A r
  obtain ⟨hA,hReady,hOK,hBound⟩:=DynamicPositive.positive_compilation H x F B t z hH hr hs hB
  have htime:boundedTime A F B=r.ticks:=boundedTime_of_ready A F B r hReady (hBound.trans hBudget)
  refine ⟨htime,hOK,?_⟩
  unfold traceAt
  rw [htime]
  exact traceWord_valid A F r.ticks hA

#print axioms compiler_rep
#print axioms compiler_exact
#print axioms actualFull_native
#print axioms record_native
#print axioms boundedTime_of_ready
#print axioms exact_generated_terminal
end
end ATG.PaperII.PositiveNativeRecord1276
