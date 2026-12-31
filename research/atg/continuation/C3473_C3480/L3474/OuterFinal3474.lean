import OuterExecution3474
import FinalMarker3442
namespace ATG.PAResearch.L3474
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem gramClauseBound3474(F m t L:A.α)
 (h:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)):
 ActualClause3474 A P F m t L:=by
 obtain ⟨ep,hEnd,_,hClose,_⟩:=h.2
 have hEnd':A.succ ep=L:=(scEq3005 A P ep).symm.trans hEnd
 have hclose:ltP A (A.add t ep) m:=(strictPA3085 A P _ _).mp hClose.2.1
 refine ⟨hEnd' ▸ succ_pos A C ep,?_,h⟩
 rw [←hEnd',(C).addS]
 exact (succ_le_lt A C _ _).mpr hclose

include P in
theorem capGlobal3474(F m width:A.α):
 CapPrefix3474 A P F m m width↔∃t L j a p,
   ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)∧
   RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) j a p∧A.succ a=width:=by
 constructor
 · rintro ⟨t,L,_,ha,j,a,p,hl,he⟩;exact ⟨t,L,j,a,p,ha.2.2,hl,he⟩
 · rintro ⟨t,L,j,a,p,hg,hl,he⟩
   have ha:=gramClauseBound3474 A P F m t L hg
   have hlt:ltP A t (A.add t L):=by
     obtain ⟨d,hd⟩:=ha.1;rw [zero_add A C] at hd;exact ⟨d,by rw [hd]⟩
   exact ⟨t,L,lt_le_trans A C _ _ _ hlt ha.2.1,ha,j,a,p,hl,he⟩

-- Legal nonempty all-hit formula: final marker takes terminal YES iff an
-- original actual literal attains supplied width. If no such literal, the
-- candidate is rejected to carry22, not global NO. All earlier frames
-- constructed by literal PA induction rather than assumed.
include P in
theorem outerFinal3474(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i W:A.α)(hNonempty:m≠A.zero)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hNames:∀t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)→
    ∀j a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) j a p→ltP A a width)
 (hHit:∀t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)→
    RawHitI M (RawWindowCode M (GlobalRawCode M F m) t L) (fun j=>(M).bit j w))
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.succ (A.add i (A.mul (N 10) m))) T)
 (h22:22<q)
 (hFinal:∀cap,StdVerifyRow3410 raw q b (outside true cap) 3 2 (if cap then q else 22) 2 (if cap then 1 else 2) 1):
 ∃r:A.α,leP A r (A.succ (A.add i (A.mul (N 10) m)))∧
 ∃cap:Bool,(cap=true↔∃t L j a p,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)∧
   RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) j a p∧A.succ a=width)∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N (if cap then q else 22))
   (tokenIp3458 A P m) (if cap then A.zero else (M).one):=by
 have hB:leP A (A.add i (A.mul (N 10) m)) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hBudget
 obtain ⟨r,hr,seen,cap,hSeen,hCap,hFrame⟩:=outerExecution3474 A P raw q b inside outside F m w width T origin i W
   hGrammar hNames hHit hTrace hMachine hWidth hTape hBase hB
 have he:seen=true:=hSeen.mpr hNonempty
 rw [he] at hFrame
 have hlt:ltP A r T:=lt_le_trans A C _ _ _ ((lt_succ_le A C _ _).mpr hr) hBudget
 have hstep:=finalMarker3442 A P raw q b (outside true cap) cap (hMachine.outsideBound true cap) h22
   (A.mul (N 3) m) T origin r W F hTrace hlt hTape.1 hFrame (hFinal cap)
 refine ⟨sc M r,?_,cap,hCap.trans (capGlobal3474 A P F m width),hstep⟩
 rw [scEq3005 A P]
 have hh:leP A (A.succ r) (A.succ (A.add i (A.mul (N 10) m))):=by
   obtain ⟨d,hd⟩:=hr;exact ⟨d,by rw [succ_add A C,hd]⟩
 exact hh
#print axioms gramClauseBound3474
#print axioms capGlobal3474
#print axioms outerFinal3474
end ATG.PAResearch.L3474
