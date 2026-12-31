import RankInject3229
import ActionDecode3229
namespace ATG.PAResearch.L3229
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.RankFormula
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
def destRel3229(q b E R r z:A.α):Prop:=
  leP A z (A.succ q)∧∀j,ltP A j b→
       ((M).bit (A.add (codeRowI M q b r) j) E↔rankBit3229 A P R b z j)
include P in
theorem destDecode3229(q b E R r:A.α)(h:CodeRows3229 A P q b E R)
    (hR:RankLocal3229 A P q b R)(hr:ltP A r (A.mul q (num M 972))):
    ∃z,destRel3229 A P q b E R r z∧∀w,destRel3229 A P q b E R r w→w=z:=by
  obtain ⟨z,hz,hbits⟩:=h.1 r hr
  refine ⟨z,⟨hz,hbits⟩,?_⟩
  intro w hw
  exact rankInject3229 A P R q b hR w z hw.1 hz
    (fun j hj=>((hw.2 j hj).symm.trans (hbits j hj)))
include P in
theorem actualCodeDecode3229(q b E R r:A.α)
    (h:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then E else R) (staticFormula .decision))
    (hr:ltP A r (A.mul q (num M 972))):
    (∃z,destRel3229 A P q b E R r z∧∀w,destRel3229 A P q b E R r w→w=z)∧
      ∀j,ltP A j (num M 11)→∃v,leP A v (num M 2)∧pairAtI M E (actionAtI M q b r j) v∧
         ∀w,pairAtI M E (actionAtI M q b r j) w→w=v:=by
  have hRank:Eval M (fun i=>if i=0 then q else b) (fun _=>R) rankFormula:=by
    have hr':=h.1
    rw [renameSformula_eval] at hr'
    exact hr'
  have hc:=codeRows3229 A P q b E R h.2
  exact ⟨destDecode3229 A P q b E R r hc ((rankExact3229 A P q b R).mp hRank) hr,
    fun j hj=>codeActionDecode3229 A P q b E R r j hc hr hj⟩
#print axioms destDecode3229
#print axioms actualCodeDecode3229
end ATG.PAResearch.L3229
