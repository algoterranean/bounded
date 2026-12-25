import PaperIConventionalSourceTotal
import PaperIConventionalSourceBridge

/-! The actual compiled streaming source suffices to transfer a native
polynomial SAT decider to an actual initialized conventional PNP machine.
This concrete inP theorem does not assume source NP-completeness. -/
namespace PaperI.ConventionalSourceMachine
open PNP.Strings PNP.Problems PNP.Intuitionistic.SATArithmetic PNP.Complexity
open ATG.PaperII PaperI.Native PaperI.ConventionalDecode PaperI.RawSearchDecisionCompiler
open PCMKernelClosure PCMNormalizeSearch
set_option maxHeartbeats 800000

theorem source_stream_exact_sat (F:Word) :
    SATLanguage (WordCode.code F) ↔ nativeSATLanguage (sourceStream F) :=
  source_translation_sat F (sourceStream F) (source_stream_properties F).2.1 (source_stream_properties F).2.2

theorem source_stream_WRep : WRep sourceStream :=
  raw_total_to_marked_WRep sourceStream source_stream_total

theorem native_polySAT_frozen_inP (h:NativePolySAT) : inP MachineComplexity.language :=
  native_stream_source_inP h sourceStream source_stream_WRep
    (fun w=>(source_stream_properties w).2.1)
    (fun w=>(source_stream_properties w).2.2)

#print axioms source_stream_exact_sat
#print axioms source_stream_WRep
#print axioms native_polySAT_frozen_inP
end PaperI.ConventionalSourceMachine
