import PrefixGlue3415
import ActualCompiler3393
import PackedEntry3395
namespace ATG.PAResearch.ROOT3415
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3393
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- This provider is only literal full trace existence, not successful
-- evaluation or witness release. In the final assembly it is proved
-- from PA induction, not postulated as a new SAT/theory premise.
def FullSearchProvider3415:Prop:=
  ∀q b n T e R F,
   Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e R F) (staticFormula .search)→
   (M).length F=sc M n→(M).bit n F→
   ∃W,Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .search)

include P in
theorem rankFromSearchTrace3415(q b n T e W F:A.α)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .search)):
    RankLocal3229 A P q b W:=by
  have hRank:Eval M (fun i=>if i=0 then q else b) (fun _=>W) rankFormula:=by
    have hh:=h.1.1
    change Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else W)
      (renameSformula (fun _=>1) rankFormula) at hh
    rw [renameSformula_eval] at hh
    exact hh
  exact (rankExact3229 A P q b W).mp hRank

-- One internally represented compiled search program works for all
-- represented inputs and horizons; its actual entry is correct as well.
include P in
theorem compilerTraceEntry3415(q b e R:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision))
    (provider:FullSearchProvider3415 A P):
    ∃b' R' e',b'=(M).length (A.succ (wrapQ A P q))∧
     RankLocal3229 A P (wrapQ A P q) b' R'∧
     Eval M (fun i=>if i=0 then wrapQ A P q else b') (fun i=>if i=0 then e' else R') (staticFormula .search)∧
     RowBits A P ATG.PAResearch.A3369.wrappedRowsD (wrapParams A P q b e R) (wrapQ A P q) b' e'∧
     ∀n T F,(M).length F=sc M n→(M).bit n F→
       ∃W,Eval M (stepEnvI M (wrapQ A P q) b' n T A.zero A.zero) (stringsI M e' W F) (validNativeTraceFormula .search)∧
         (ltP A A.zero T→SFrame A P (wrapQ A P q) b' n T (sc M A.zero) (M).one (M).one W (initH A P) (initV A P)∧
           (M).bit (sOutLen M (wrapQ A P q) b' n T (sc M A.zero) A.zero) W):=by
  obtain ⟨b',R',e',hwidth,hR,hStatic,hLen,hBits⟩:=actualWitnessCode A P q b e R hs
  have hRows:RowBits A P ATG.PAResearch.A3369.wrappedRowsD (wrapParams A P q b e R) (wrapQ A P q) b' e':=hBits
  refine ⟨b',R',e',hwidth,hR,hStatic,hRows,?_⟩
  intro n T F hf hm
  obtain ⟨W,hW⟩:=provider (wrapQ A P q) b' n T e' R' F hStatic hf hm
  refine ⟨W,hW,?_⟩
  intro ht
  have hr:=rankFromSearchTrace3415 A P (wrapQ A P q) b' n T e' W F hW
  exact actualPackedWidthEntry A P (wrapParams A P q b e R) (wrapQ A P q) b' n T e' W F
    rfl hwidth.symm hwidth rfl hRows hW.2 hr ht

#print axioms rankFromSearchTrace3415
#print axioms compilerTraceEntry3415
end ATG.PAResearch.ROOT3415
