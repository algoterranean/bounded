import SearchStepUnique3411
import OutputAdvance3379
namespace ATG.PAResearch.ROOT3463
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3411 ATG.PAResearch.D3404
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Genuine actual output length is nondecreasing, and every prior
-- represented output bit is retained by each physical live/frozen step.
include P in
theorem outputStep3463(q b n T i e W F out:A.α)
 (hs:sShape M q b n T i W)(hStep:sStep M q b n T i e W F)
 (hk:leP A out T)(hb:(M).bit (sOutLen M q b n T i out) W):
 ∃l,leP A out l∧leP A l T∧(M).bit (sOutLen M q b n T (sc M i) l) W∧
 ∀j,ltP A j out→((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (sc M i) j) W):=by
 obtain ⟨s,hS,hbS,hLive,hFreeze⟩:=hStep
 by_cases hlt:ltP A s q
 · obtain ⟨ip,hip,hipb,a,ha,has,w0,h0,w1,h1,hread,hstate,hinput,hwork,hout⟩:=
      hLive ((strictPA3085 A P _ _).mpr hlt)
   obtain ⟨old,hold,hOld,new,hnew,hNew,act,hact,hAct,hr,hpre⟩:=hout
   have he:=outputLength_unique A P q b n T i W old out hs.2.2.2 hold hk hOld hb
   subst old
   refine ⟨new,?_,hnew,hNew,?_⟩
   · rcases hr with ⟨_,rfl⟩|⟨_,he,_⟩
     · exact le_refl A C _
     · rw [he,scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
   · intro j hj;exact hpre j (le_trans A C _ _ _ (lt_le A _ _ hj) hk) ((strictPA3085 A P _ _).mpr hj)
 · have hterm:leP A q s:=not_lt_le A C _ _ hlt
   have pairW:SearchSame3404 A P q b n T i (sc M i) W W:=
     searchSame3404 A P q b n T i (sc M i) W W
       (fun j hj=>(hFreeze hterm j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).symm)
   exact ⟨out,le_refl A C _,hk,(pairW.len out hk).mpr hb,
      fun j hj=>(pairW.out j (le_trans A C _ _ _ (lt_le A _ _ hj) hk)).symm⟩
#print axioms outputStep3463
end ATG.PAResearch.ROOT3463
