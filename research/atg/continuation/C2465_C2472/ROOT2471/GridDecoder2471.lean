import GridPayload2471
import GridExtract2469
import BufferedGrid2471

namespace ATG.PaperII.SearchShadow2463
open PaperI.Native
open PaperI.ConventionalTrack PaperI.ConventionalInit
open ATG.PaperII.GridExtract2469 (payload bits)
open PNP.Intuitionistic.SATArithmetic.BlockMachine (symbolOfCode)
noncomputable section

theorem digit_payload2471 (v:Fin 4):bits (payload (symbolOfCode v))=digitBits v.val:=by
  fin_cases v <;> rfl

theorem grid_extractor_payload2471 (F:Bits)(c:Config)(T H:Nat)(h:c.output.length≤H+1):
    (nativeGrid F (shadowConfig T c) H).flatMap
      (fun col=>bits (payload (symbolOfCode (col 3).value)))=c.output:=by
  simp only [digit_payload2471]
  exact grid_output2471 F c T H h

#print axioms grid_extractor_payload2471
end
end ATG.PaperII.SearchShadow2463
