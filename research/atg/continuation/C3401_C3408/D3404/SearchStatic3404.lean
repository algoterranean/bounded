import StaticKeep3253
import SearchPrefix3399
namespace ATG.PAResearch.D3404
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.ROOT3399 ATG.PAResearch.Z3379
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem searchCodeKeep3404(q b e W V:A.α)
    (h:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else W) (fullCodeFormula .search))
    (hkeep:∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W)):
    Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else V) (fullCodeFormula .search):=by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_ ,h.2.2.2.2.2.2⟩
  have hh:=h.2.2.2.2.2.1
  simp [fullCodeFormula,Eval,evalTerm,all,existsN,free,len,le,lt,bit,
    PaperI.NativeFormula.and,imp,PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,numeral,evalNumeral,push,
    fields,tapes,scans,←iff_iff_implies_and_implies,add_assoc A C] at hh ⊢
  intro r hr hne
  obtain ⟨z,hz,hDest⟩:=hh r hr hne
  refine ⟨z,hz,?_⟩
  intro j hj hne'
  have hz':leP A z (A.succ q):=by
    change leP A z (A.add q (oneA A)) at hz
    rwa [add_one A C] at hz
  have hj':ltP A j b:=(strictPA3085 A P _ _).mp ⟨hj,hne'⟩
  exact (hDest j hj hne').trans ((hkeep _ (rankOffset3253 A P q b z j hz' hj')).symm)
include P in
theorem searchStaticKeep3404(q b n T e W V F:A.α)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (staticFormula .search))
    (hlen:leP A (rankSize2965 A P q b) ((M).length V))
    (hkeep:∀a,ltP A a (rankSize2965 A P q b)→((M).bit a V↔(M).bit a W)):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e V F) (staticFormula .search):=by
  change Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else W) (staticFormula .search) at h
  change Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else V) (staticFormula .search)
  have hR:=h.1
  rw [renameSformula_eval] at hR
  have hh:=rankLocalKeep3253 A P q b W V ((rankExact3229 A P q b W).mp hR) hlen hkeep
  refine ⟨?_,searchCodeKeep3404 A P q b e W V h.2 hkeep⟩
  change Eval M _ _ (renameSformula (fun _=>1) rankFormula)
  rw [renameSformula_eval]
  exact (rankExact3229 A P q b V).mpr hh
#print axioms searchCodeKeep3404
#print axioms searchStaticKeep3404
end ATG.PAResearch.D3404
