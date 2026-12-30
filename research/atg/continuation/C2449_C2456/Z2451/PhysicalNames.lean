import PhysicalCoverage
import UniformSeedRows2451
import PaperIIDynamicConfigIndexFull
import PaperIISourceOrdinaryValid1070
import PaperIISourceCNComplete
namespace ATG.PaperII.BatchPhysical2451
open PaperI.Native Loader PCMKernelClosure PCMWordCompFull
open CanonicalClockNative (U)
open ATG.PaperII.BatchPrefixRuntime (seedCode_WRep rankName traceName clockName commonDegree)
open PaperI.NativeFormula
noncomputable section
set_option maxHeartbeats 1000000

/-- Genuine bounded source-native code and rank word generation, with no
premise that a proposed output word belongs to a represented hull. -/
theorem solver_names_native {n:Nat}(body:PNP.TM.TM n):
    ∃ f g:Word→Word,WRep f ∧ WRep g ∧
      ∀ m,f (U m)=markedCode .decision (solverCode body m) ∧
        g (U m)=rankName (solverCode body m):=by
  obtain ⟨f,hf,he⟩:=seedCode_WRep (sourceCode body) (sourceCode_legal body)
  let g:=fun w=>SourceOrdinaryValid1070.rankNative (f w)
  have hg:WRep g:=wordComp _ _ SourceOrdinaryValid1070.rankNative_rep hf
  refine ⟨f,g,hf,hg,fun m=>⟨he m,?_⟩⟩
  change SourceOrdinaryValid1070.rankNative (f (U m))=rankName (solverCode body m)
  rw [he m,SourceOrdinaryValid1070.rankNative]
  change mark (DynamicTraceAssembly.rankStream (SourceOrdinaryValid1070.rankArgs (markedCode .decision (solverCode body m))))=rankName (solverCode body m)
  have hargs:SourceOrdinaryValid1070.rankArgs (markedCode .decision (solverCode body m))=
      DynamicTraceAssembly.input (solverCode body m) [] 0:=by
    rfl
  rw [hargs,DynamicTraceAssembly.rankStream_exact _ _ _ (solverCode_legal body m)]
  change mark (rankRows (solverCode body m).q).flatten=mark (rankWord _ _ _)
  congr 1
  unfold rankWord
  rw [PCMCodecTotal.list_concat _ _ _ (by simp [rankRows])]
  simp [bitsCodec]

/-- Actual bounded physical row construction + record flattening are
already implemented in the historical native source library. Use those
exact routines, not existential physical record names. -/
theorem bounded_trace_WRep :
    ∃ f:Word→Word,WRep f ∧∀ A F T,Legal .decision A →
      f (DynamicTraceAssembly.input A F T)=traceName A F T (CanonicalRecords.records A F T):=by
  obtain ⟨f,hf,he⟩:=DynamicConfigIndexFull.actualRowAt_native
  refine ⟨DynamicTraceAssembly.trace f,DynamicTraceAssembly.trace_rep _ hf,?_⟩
  intro A F T hA
  exact DynamicTraceAssembly.trace_exact _ he _ _ _ hA

/-- The verified historical genuine capped-clock recurrence compiler
produces all one-hot rows, including variable internal degree. -/
theorem bounded_clock_WRep :
    ∃ f:Word→Word,WRep f ∧∀ b T d,
      f (ConePack.encode [U b,U T,U d])=clockName b T d:=by
  obtain ⟨f,hf,he⟩:=CanonicalClockNative.clock_from_formed_recursion SourceCNComplete.recursion_native
  refine ⟨f,hf,fun b T d=>?_⟩
  rw [he]
  unfold CanonicalRecords.clockWord clockName
  simp [List.map_map,Function.comp_def]

#print axioms solver_names_native
#print axioms bounded_trace_WRep
#print axioms bounded_clock_WRep
end
end ATG.PaperII.BatchPhysical2451
