import Canonical3409
import SearchTotal3415
namespace ATG.PAResearch.A3409
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.ROOT3415
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Source actual decision syntax alone provides every finite physical
-- horizon of the actual compiled W_e. The same W satisfies WidthCtx.
include P in
theorem compiledWidthCtx(q b e R:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)):
    ∃b' e',∀n T F,(M).length F=sc M n→(M).bit n F→∃W,
      WidthCtx A P (wrapParams A P q b e R) (wrapQ A P q) b' n T e' W F:=by
  obtain ⟨b',R',e',hb',hR',hStatic,hBits,hGen⟩:=actualCompiledTrace3415 A P q b e R hs
  refine ⟨b',e',fun n T F hlen hF=>?_⟩
  obtain ⟨W,hTrace,hEntry⟩:=hGen n T F hlen hF
  have hRank:=hTrace.1.1
  rw [renameSformula_eval] at hRank
  have hRank':RankLocal3229 A P (wrapQ A P q) b' W:=(rankExact3229 A P _ _ _).mp hRank
  exact ⟨W,⟨rfl,hb'.symm,hb',wrapQLower A P q,hBits,hRank',hTrace.2⟩⟩

#print axioms compiledWidthCtx
end ATG.PAResearch.A3409
