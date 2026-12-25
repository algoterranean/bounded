import PaperIIPCMFirstBitNormalized
import PaperIIPCMRemaining1051
namespace ATG.PaperII.PCMBooleanComp
open PaperI.Native PCMKernelClosure

theorem boolComp (f : Word→Bool) (g : Word→Word) (hf:BRep f) (hg:WRep g) :
    BRep (fun F=>f (g F)) :=
  PCMFirstBitNormalized.boolComp_of_wordComp PCMWordCompFull.wordComp f g hf hg

#print axioms boolComp
end ATG.PaperII.PCMBooleanComp
