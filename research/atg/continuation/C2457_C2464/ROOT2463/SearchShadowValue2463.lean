import SearchShadowRun2463
import PaperIIPCMClocked

namespace ATG.PaperII.SearchShadow2463
open PaperI.Native Loader
open FairProducer (iterate iterate_chain)
open PCMClocked PCMEnum
noncomputable section
set_option maxHeartbeats 1500000

/-- Exact historical clocked searchValue, including its reject/timeout
convention, obtained from the decision shadow at the actual common
clock. The dynamic serializer/record decoder remains to implement as
a uniform physical WRep program; the execution equation is complete. -/
theorem searchValue_shadow (r:Routine)(C:Code)(F:Bits)
    (hparse:parseMarked .search r.code=some C)(hC:Legal .search C):
    let T:=(F.length+2)^r.degree
    let z:=iterate (step .decision (some (shadowCode C)) F)
      (initial .decision (some (shadowCode C)) T) T
    searchValue r (mark F)=if z.state==(shadowCode C).q then extractedOutput z else [] :=by
  dsimp only
  let T:=(F.length+2)^r.degree
  have hlast:actualLast .search r.code (mark F) r.degree=
      some (C,iterate (step .search (some C) F) (initial .search (some C) T) T):=by
    unfold actualLast
    rw [hparse,unmark_mark]
    simp only [Bind.bind,Option.bind]
    rw [iterate_chain]
  rw [searchValue,hlast]
  exact search_from_shadow C F T hC

#print axioms searchValue_shadow
end
end ATG.PaperII.SearchShadow2463
