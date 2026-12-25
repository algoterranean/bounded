import PaperIIPCMFirstBit
import PaperIIPCMNormalizeSearch
namespace ATG.PaperII.PCMFirstBitNormalized
open PaperI.Native PCMKernelClosure

theorem singleton (f : Word→Bool) (h:WRep (fun F=>asBit (f F))) : BRep f :=
  PCMFirstBit.from_total_singleton f (PCMNormalizeSearch.normalize_WRep h)

theorem boolComp_of_wordComp
    (wc : ∀ f g, WRep f → WRep g → WRep (fun F=>f (g F)))
    (f : Word→Bool) (g : Word→Word) (hf:BRep f) (hg:WRep g) :
    BRep (fun F=>f (g F)) :=
  singleton _ (wc _ _ (PCMBoolWordFull.boolWord f hf) hg)

#print axioms singleton
#print axioms boolComp_of_wordComp
end ATG.PaperII.PCMFirstBitNormalized
