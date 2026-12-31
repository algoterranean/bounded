import PowerAbsorb3321
import SourceReply3459
import WrapperBound3479
namespace ATG.PAResearch.ROOT3495
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3269 ATG.PAResearch.L3277 ATG.PAResearch.L3321
open ATG.PAResearch.Z3459 ATG.PAResearch.ROOT3479
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "pw" => powRun A P

-- The actual source terminal record exists for a correct ordinary
-- source e,d and every actual marked child, with a *common* internal
-- clock bound determined by the maximum raw query length Q. This is
-- a theorem about the original source record, not physical target core
-- execution: no target simulation is inferred without that bridge.
include P in
theorem sourceWindow3495(e d F N Q:A.α)
 (hsolve:∀z,¬NumericBad A P e d z)(hhead:@RawHead3331 M F N)
 (hQ:leP A (A.mul (nv M 3) N) Q):
 ∃q b n t Z,∃ans:Bool,
   Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z F) (firstRecord ans)∧
   n=A.mul (nv M 3) N∧leP A n Q∧leP A t (pw (A.add Q (twoA A)) d)∧
   (if ans then NumericSat A P F else ¬NumericSat A P F):=by
 have hc:(NumericTerminal A P true e F d∧NumericSat A P F)∨
      (NumericTerminal A P false e F d∧¬NumericSat A P F):=by
   by_contra hn
   exact hsolve F ⟨headMarkCheck3459 A P F N hhead,hn⟩
 have get (ans:Bool)(ht:NumericTerminal A P ans e F d):
   ∃q b n t Z,Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z F) (firstRecord ans)∧
     n=A.mul (nv M 3) N∧leP A n Q∧leP A t (pw (A.add Q (twoA A)) d):=by
   obtain ⟨q,b,n,t,Z,T,hrec,hT,hbound⟩:=powerFirst3277 A P ans e F d ht
   have hh:=prefixFromTrace3269 A P q b n t e Z F ((firstRecordExact3229 A P q b n t e Z F ans).mp hrec).1
   have hn:n=A.mul (nv M 3) N:=by
     have h1:=hhead.1
     rw [actual_suc A P] at h1
     exact (C).inj _ _ (hh.lenF.symm.trans h1)
   have hq:leP A n Q:=hn.symm ▸ hQ
   have hbase:leP A (A.add n (twoA A)) (A.add Q (twoA A)):=by
     rw [add_comm A C n _,add_comm A C Q _]
     exact add_mono_left A C _ _ _ hq
   have hm:=powerBaseMono3321 A P _ _ d hbase
   have hTeq:T=pw (A.add n (twoA A)) d:=(powRun_graph A P _ _ _).mp hT
   exact ⟨q,b,n,t,Z,hrec,hn,hq,le_trans A C _ _ _ (hTeq ▸ hbound) hm⟩
 rcases hc with ⟨ht,hs⟩|⟨ht,hs⟩
 · obtain ⟨q,b,n,t,Z,hrec,hn,hq,hb⟩:=get true ht
   exact ⟨q,b,n,t,Z,true,hrec,hn,hq,hb,hs⟩
 · obtain ⟨q,b,n,t,Z,hrec,hn,hq,hb⟩:=get false ht
   exact ⟨q,b,n,t,Z,false,hrec,hn,hq,hb,hs⟩

-- Even an unclocked actual firstRecord subsequently extracted from a
-- physical core has the same internally bounded elapsed time. Uses
-- exact historical signature/header and first-time uniqueness.
include P in
theorem extractedSourceWindow3495(e d F N Q q b n t Z:A.α)(ans:Bool)
 (hsolve:∀z,¬NumericBad A P e d z)(hhead:@RawHead3331 M F N)
 (hQ:leP A (A.mul (nv M 3) N) Q)
 (hrec:Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z F) (firstRecord ans)):
 leP A t (pw (A.add Q (twoA A)) d):=by
 obtain ⟨q',b',n',t',Z',ans',hrec',_,_,ht',_⟩:=sourceWindow3495 A P e d F N Q hsolve hhead hQ
 have hV:=prefixFromTrace3269 A P q b n t e Z F ((firstRecordExact3229 A P q b n t e Z F ans).mp hrec).1
 have hW:=prefixFromTrace3269 A P q' b' n' t' e Z' F ((firstRecordExact3229 A P q' b' n' t' e Z' F ans').mp hrec').1
 obtain ⟨hq,hb⟩:=headerWidthUnique3229 A P q b q' b' e Z Z' hV.static hW.static
 have hn:n=n':=(C).inj _ _ (hV.lenF.symm.trans hW.lenF)
 subst q';subst b'
 rw [←hn] at hrec'
 rcases le_total A C t t' with ht|ht
 · exact le_trans A C _ _ _ ht ht'
 · have he: t'=t:=(orderedTerminal3269 A P q b n t t' e Z Z' F ans ans' ht hrec hrec').1
   rwa [he] at ht'

#print axioms sourceWindow3495
#print axioms extractedSourceWindow3495
end ATG.PAResearch.ROOT3495
