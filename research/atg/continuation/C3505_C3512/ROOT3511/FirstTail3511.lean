import BlankTail3511
namespace ATG.PAResearch.ROOT3511
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253 ATG.PAResearch.ROOT3503
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open Arithmetic (feval)
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

def tailBoundD3511:DFormula:=.imp (dle (.var 0) (.var 5)) tailD3511
def tailEnv3511(q b n T e W F:A.α):A.Env:=
 Arithmetic.push W (fun j=>if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then e else F)

include P in
theorem tailBoundExact3511(q b n T e W F i:A.α):
 feval E (Arithmetic.push i (tailEnv3511 A q b n T e W F)) tailBoundD3511↔
 (leP A i T→blankTail3511 A P q b n T i W):=by
 unfold tailBoundD3511
 change (feval E _ (dle _ _)→feval E _ tailD3511)↔_
 rw [Arithmetic.dle_eval E H]
 change (leP A i T→feval E (Arithmetic.push i (tailEnv3511 A q b n T e W F)) tailD3511)↔_
 exact imp_congr Iff.rfl (tailDExact3511 A P q b n T e W F i)

-- For an actual first terminal history every preceding step is live.
include P in
theorem firstRecordTail3511(q b n T e W F i:A.α)(v:Bool)
 (hrec:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (firstRecord v))
 (hi:leP A i T):blankTail3511 A P q b n T i W:=by
 obtain ⟨hvalid,⟨_,hlive⟩,_⟩:=(firstRecordExact3229 A P q b n T e W F v).mp hrec
 have htrace:=prefixFromTrace3269 A P q b n T e W F hvalid
 let ρ:=tailEnv3511 A q b n T e W F
 have hb:feval E (Arithmetic.push A.zero ρ) tailBoundD3511:=
   (tailBoundExact3511 A P q b n T e W F A.zero).mpr (fun _=>tailStart3511 A P q b n T e W F htrace.init)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) tailBoundD3511):
   feval E (Arithmetic.push (A.succ k) ρ) tailBoundD3511:=by
   apply (tailBoundExact3511 A P q b n T e W F (A.succ k)).mpr
   intro hkT
   have hlt:ltP A k T:=(succ_le_lt A C _ _).mp hkT
   have hle:=lt_le A _ _ hlt
   have hp:blankTail3511 A P q b n T k W:=(tailBoundExact3511 A P q b n T e W F k).mp hk hle
   obtain ⟨s,hs,hb,hgo,_⟩:=(dynStepExact M q b n T k e W F).mp (htrace.step k hlt)
   have hsq:=liveState3269 A P q b n T k s W hs hb (hlive k hlt)
   obtain ⟨h,_,_,a,_,_,w0,_,w1,_,w2,_,w3,_,w4,_,_,hnext,hinput,hwork⟩:=hgo ((strictPA3085 A P _ _).mpr hsq)
   exact tailStep3511 A P q b n T k W (scanRowI M s a w0 w1 w2 w3 w4) e hp
     (htrace.shape k hle) (htrace.shape _ hkT) hwork
 exact (tailBoundExact3511 A P q b n T e W F i).mp (expanded_induction A C tailBoundD3511 ρ hb hs i) hi

include P in
theorem firstRecordBlankCell3511(q b n T e W F i j x:A.α)(v:Bool)
 (hr:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (firstRecord v))
 (hi:leP A i T)(hj:ltP A j (num M 5))(hx:leP A x T)(hix:ltP A i x):
 (¬(M).bit (headAtI M q b n T i j x) W)∧
 pairAtI M W (cellAtI M q b n T i j x) A.zero:=by
 have htrace:=prefixFromTrace3269 A P q b n T e W F ((firstRecordExact3229 A P q b n T e W F v).mp hr).1
 obtain ⟨⟨p,hpi,_,hh⟩,_⟩:=(htrace.shape i hi).2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
 refine ⟨?_,firstRecordTail3511 A P q b n T e W F i v hr hi j x hj hx hix⟩
 intro hb
 have he: x=p:=(hh x hx).mp hb
 rw [he] at hix
 exact lt_irrefl A C i (lt_le_trans A C _ _ _ hix hpi)

#print axioms tailBoundExact3511
#print axioms firstRecordTail3511
#print axioms firstRecordBlankCell3511
end ATG.PAResearch.ROOT3511
